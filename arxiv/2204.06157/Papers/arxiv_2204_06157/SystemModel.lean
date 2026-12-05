module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongwu Liu, Zhiquan Bai, Hongjiang Lei,
   Gaofeng Pan, Kyeong Jin Kim, Theodoros A. Tsiftsis, "A New Rate Splitting Strategy for Uplink
   CR-NOMA Systems", arXiv:2204.06157 (v1), https://arxiv.org/abs/2204.06157. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import PaperLib.Probability.Distributions.ExponentialThreshold
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# System Model and Rate Splitting Strategy for Uplink CR-NOMA

This module formalizes the uplink cognitive radio inspired NOMA (CR-NOMA) system model,
complex Rayleigh fading channel gains, interference threshold, SINRs, achievable rates, and
the adaptive rate splitting (RS) strategy across Cases I–III from Section II of Liu et al.,
`arXiv:2204.06157v1`.

## Main declarations

* `Papers.arxiv_2204_06157.channelGain`,
  `Papers.arxiv_2204_06157.hasLaw_channelGain_zero`,
  `Papers.arxiv_2204_06157.hasLaw_channelGain_one`,
  `Papers.arxiv_2204_06157.indepFun_channelGain`: Rayleigh power gains derived from a
  centered circularly symmetric complex Gaussian channel vector
  `TauCeti.Probability.properComplexGaussianMeasure 0 1`.
* `Papers.arxiv_2204_06157.targetSnr`, `Papers.arxiv_2204_06157.etaParam`,
  `Papers.arxiv_2204_06157.interferenceThreshold`: target SNR thresholds `ε_i`, normalized
  thresholds `η_i = ε_i / P_i`, and primary interference threshold `τ`.
* `Papers.arxiv_2204_06157.sinr11`, `Papers.arxiv_2204_06157.sinr0`,
  `Papers.arxiv_2204_06157.sinr12`, `Papers.arxiv_2204_06157.rate0`,
  `Papers.arxiv_2204_06157.rate11`, `Papers.arxiv_2204_06157.rate12`,
  `Papers.arxiv_2204_06157.rate1`: received SINRs and achievable rates under SIC decoding
  order `x₁₁ → x₀ → x₁₂`.
* `Papers.arxiv_2204_06157.rsAlpha`, `Papers.arxiv_2204_06157.rsAchievableRate1`,
  `Papers.arxiv_2204_06157.rateCaseI`, `Papers.arxiv_2204_06157.rateCaseII`,
  `Papers.arxiv_2204_06157.rateCaseIII`: adaptive power allocation and Case I–III rates,
  with primary QoS preservation (`rate0_rsAlpha_lt_target_iff_omaRate0_lt`) and Case II rate
  optimality proofs.

## Source correspondence

* `RS_CR_NOMA-arxiv.tex`, `arXiv:2204.06157v1`:
  * Section II-A (`RS_CR_NOMA-arxiv.tex:165-195`): channel model, `τ` (Eq. (1)), SINRs, rates.
  * Section II-B (`RS_CR_NOMA-arxiv.tex:196-225`): Cases I–III (Eqs. (3)–(5)), `R₀ ≥ Rhat₀`.

## Formalization Notes

* None in Section II. Outage events, closed-form expressions, and verified errata appear in
  `OutageEvents.lean`, `OutageExpressions.lean`, and `Errata.lean`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ComplexOrder

namespace Papers.arxiv_2204_06157

/-! ### Channel Model and Complex Rayleigh Fading -/

/-- The power channel gain `|h|² = ‖h‖²` of a complex channel coefficient `h : ℂ`. -/
def channelGain (z : ℂ) : ℝ := ‖z‖ ^ 2

/-- Definition lemma for `channelGain`. -/
theorem channelGain_def (z : ℂ) : channelGain z = ‖z‖ ^ 2 := by rfl

/-- Channel gains are always nonnegative. -/
@[simp]
theorem channelGain_nonneg (z : ℂ) : 0 ≤ channelGain z := by
  rw [channelGain_def]
  exact sq_nonneg ‖z‖

/-- Channel gain is measurable. -/
@[fun_prop]
theorem measurable_channelGain : Measurable channelGain := by
  change Measurable (fun z : ℂ ↦ channelGain z)
  simp_rw [channelGain_def]
  exact continuous_norm.measurable.pow_const 2

/-- Any measure under which a channel vector `h : Ω → Fin 2 → ℂ` has law
`properComplexGaussianMeasure 0 1` is a probability measure. -/
theorem isProbabilityMeasure_of_hasLaw_complexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {h : Ω → Fin 2 → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) :
    IsProbabilityMeasure P :=
  hh.isProbabilityMeasure

/-- The primary user channel gain `g₀ = |h₀|²` follows `expMeasure 1`. -/
theorem hasLaw_channelGain_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → Fin 2 → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) :
    HasLaw (fun ω ↦ channelGain (h ω 0)) (expMeasure 1) P := by
  have h1 : Matrix.PosSemidef (1 : Matrix (Fin 2) (Fin 2) ℂ) := Matrix.PosSemidef.one
  have hpos : 0 < ((1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re := by simp
  have hlaw := hasLaw_normSq_properComplexGaussian hh h1 0 hpos
  simpa [channelGain_def] using hlaw

/-- The secondary user channel gain `g₁ = |h₁|²` follows `expMeasure 1`. -/
theorem hasLaw_channelGain_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → Fin 2 → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) :
    HasLaw (fun ω ↦ channelGain (h ω 1)) (expMeasure 1) P := by
  have h1 : Matrix.PosSemidef (1 : Matrix (Fin 2) (Fin 2) ℂ) := Matrix.PosSemidef.one
  have hpos : 0 < ((1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1).re := by simp
  have hlaw := hasLaw_normSq_properComplexGaussian hh h1 1 hpos
  simpa [channelGain_def] using hlaw

/-- The primary and secondary channel gains `g₀` and `g₁` are independent. -/
theorem indepFun_channelGain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → Fin 2 → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) :
    IndepFun (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1)) P := by
  have h1 : Matrix.PosSemidef (1 : Matrix (Fin 2) (Fin 2) ℂ) := Matrix.PosSemidef.one
  have h01 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by simp
  simpa [channelGain_def] using indepFun_normSq_properComplexGaussian_of_diagonal hh h1 h01

/-- Concrete non-vacuity witness: the canonical proper complex Gaussian space on `Fin 2 → ℂ`
realizes the system channel assumptions. -/
theorem exists_crNomaChannel_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (h : Ω → Fin 2 → ℂ),
      HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P :=
  ⟨Fin 2 → ℂ, inferInstance, TauCeti.Probability.properComplexGaussianMeasure 0 1,
    inferInstance, id, ⟨aemeasurable_id, Measure.map_id⟩⟩

/-! ### System Parameters, Interference Threshold, SINRs, and Rates -/

/-- Target SNR threshold `ε = 2 ^ Rhat - 1` associated with target rate `Rhat` (BPCU). -/
def targetSnr (Rhat : ℝ) : ℝ := (2 : ℝ) ^ Rhat - 1

/-- Definition lemma for `targetSnr`. -/
theorem targetSnr_def (Rhat : ℝ) : targetSnr Rhat = (2 : ℝ) ^ Rhat - 1 := by rfl

/-- `1 + targetSnr Rhat = 2 ^ Rhat`. -/
@[simp]
theorem one_add_targetSnr (Rhat : ℝ) : 1 + targetSnr Rhat = (2 : ℝ) ^ Rhat := by
  rw [targetSnr_def]; ring

/-- If `0 < Rhat`, then `0 < targetSnr Rhat`. -/
theorem targetSnr_pos {Rhat : ℝ} (hR : 0 < Rhat) : 0 < targetSnr Rhat := by
  rw [targetSnr_def, sub_pos]
  exact Real.one_lt_rpow (by norm_num) hR

/-- If `0 ≤ Rhat`, then `0 ≤ targetSnr Rhat`. -/
theorem targetSnr_nonneg {Rhat : ℝ} (hR : 0 ≤ Rhat) : 0 ≤ targetSnr Rhat := by
  rw [targetSnr_def, sub_nonneg]
  exact Real.one_le_rpow (by norm_num) hR

/-- Rate outage equivalence: for `0 ≤ x`, `log₂(1 + x) < Rhat ↔ x < targetSnr Rhat`. -/
theorem logb_two_one_add_lt_iff {x Rhat : ℝ} (hx : 0 ≤ x) :
    Real.logb 2 (1 + x) < Rhat ↔ x < targetSnr Rhat := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) (by linarith),
    targetSnr_def, lt_sub_iff_add_lt']

/-- Rate achievability equivalence: for `0 ≤ x`, `Rhat ≤ log₂(1 + x) ↔ targetSnr Rhat ≤ x`. -/
theorem le_logb_two_one_add_iff {x Rhat : ℝ} (hx : 0 ≤ x) :
    Rhat ≤ Real.logb 2 (1 + x) ↔ targetSnr Rhat ≤ x := by
  rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by linarith),
    targetSnr_def, sub_le_iff_le_add']

/-- Strict rate achievability equivalence: for `0 ≤ x`,
`Rhat < log₂(1 + x) ↔ targetSnr Rhat < x`. -/
theorem lt_logb_two_one_add_iff {x Rhat : ℝ} (hx : 0 ≤ x) :
    Rhat < Real.logb 2 (1 + x) ↔ targetSnr Rhat < x := by
  rw [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by linarith),
    targetSnr_def, sub_lt_iff_lt_add']

/-- Normalized outage threshold `η = ε / P_pow`. -/
def etaParam (ε P_pow : ℝ) : ℝ := ε / P_pow

/-- Definition lemma for `etaParam`. -/
theorem etaParam_def (ε P_pow : ℝ) : etaParam ε P_pow = ε / P_pow := by rfl

/-- Positivity of `etaParam`. -/
theorem etaParam_pos {ε P_pow : ℝ} (hε : 0 < ε) (hP : 0 < P_pow) : 0 < etaParam ε P_pow := by
  rw [etaParam_def]
  exact div_pos hε hP

/-- Nonnegativity of `etaParam`. -/
theorem etaParam_nonneg {ε P_pow : ℝ} (hε : 0 ≤ ε) (hP : 0 ≤ P_pow) : 0 ≤ etaParam ε P_pow := by
  rw [etaParam_def]
  exact div_nonneg hε hP

/-- Interference threshold `τ = max 0 (P₀ g₀ / ε₀ - 1)` (Eq. (1)). -/
def interferenceThreshold (P₀ ε₀ g₀ : ℝ) : ℝ := max 0 (P₀ * g₀ / ε₀ - 1)

/-- Definition lemma for `interferenceThreshold`. -/
theorem interferenceThreshold_def (P₀ ε₀ g₀ : ℝ) :
    interferenceThreshold P₀ ε₀ g₀ = max 0 (P₀ * g₀ / ε₀ - 1) := by rfl

/-- `interferenceThreshold` is nonnegative. -/
@[simp]
theorem interferenceThreshold_nonneg (P₀ ε₀ g₀ : ℝ) :
    0 ≤ interferenceThreshold P₀ ε₀ g₀ := by
  rw [interferenceThreshold_def]
  exact le_max_left _ _

/-- `interferenceThreshold` is measurable as a function of `g₀`. -/
@[fun_prop]
theorem measurable_interferenceThreshold (P₀ ε₀ : ℝ) :
    Measurable (interferenceThreshold P₀ ε₀) := by
  change Measurable fun g₀ : ℝ ↦ interferenceThreshold P₀ ε₀ g₀
  simp_rw [interferenceThreshold_def]
  exact measurable_const.max (((measurable_const.mul measurable_id).div_const ε₀).sub_const 1)

/-- Positivity characterization: `0 < τ ↔ η₀ < g₀`. -/
theorem interferenceThreshold_pos_iff {P₀ ε₀ g₀ : ℝ} (hP₀ : 0 < P₀) (hε₀ : 0 < ε₀) :
    0 < interferenceThreshold P₀ ε₀ g₀ ↔ etaParam ε₀ P₀ < g₀ := by
  rw [interferenceThreshold_def, lt_max_iff]
  simp only [lt_irrefl, false_or, sub_pos, lt_div_iff₀ hε₀, etaParam_def, div_lt_iff₀ hP₀]
  constructor <;> intro h <;> linarith

/-- Zero characterization: `τ = 0 ↔ g₀ ≤ η₀`. -/
theorem interferenceThreshold_eq_zero_iff {P₀ ε₀ g₀ : ℝ} (hP₀ : 0 < P₀) (hε₀ : 0 < ε₀) :
    interferenceThreshold P₀ ε₀ g₀ = 0 ↔ g₀ ≤ etaParam ε₀ P₀ := by
  rw [← not_lt, ← interferenceThreshold_pos_iff hP₀ hε₀]
  exact ⟨fun h ↦ h.le.not_gt,
    fun h ↦ le_antisymm (not_lt.mp h) (interferenceThreshold_nonneg _ _ _)⟩

/-- Explicit value of `τ` when `τ > 0`. -/
theorem interferenceThreshold_of_pos {P₀ ε₀ g₀ : ℝ}
    (hτ : 0 < interferenceThreshold P₀ ε₀ g₀) :
    interferenceThreshold P₀ ε₀ g₀ = P₀ * g₀ / ε₀ - 1 := by
  rw [interferenceThreshold_def] at hτ ⊢
  rcases lt_max_iff.mp hτ with h0 | h1
  · exact absurd h0 (lt_irrefl _)
  · exact max_eq_right h1.le

/-- `1 + τ = P₀ g₀ / ε₀` whenever `τ > 0`. -/
theorem one_add_interferenceThreshold_of_pos {P₀ ε₀ g₀ : ℝ}
    (hτ : 0 < interferenceThreshold P₀ ε₀ g₀) :
    1 + interferenceThreshold P₀ ε₀ g₀ = P₀ * g₀ / ε₀ := by
  rw [interferenceThreshold_of_pos hτ]
  ring

/-- OMA achievable rate of the primary user `U₀`: `log₂(1 + P₀ g₀)`. -/
def omaRate0 (P₀ g₀ : ℝ) : ℝ := Real.logb 2 (1 + P₀ * g₀)

/-- Definition lemma for `omaRate0`. -/
theorem omaRate0_def (P₀ g₀ : ℝ) : omaRate0 P₀ g₀ = Real.logb 2 (1 + P₀ * g₀) := by rfl

/-- When `0 < P₀`, `0 < Rhat₀`, and `0 ≤ g₀`, `τ > 0` iff `U₀` strictly exceeds its target rate
in OMA. -/
theorem omaRate0_gt_iff_threshold_pos {P₀ Rhat₀ g₀ : ℝ} (hP₀ : 0 < P₀) (hR₀ : 0 < Rhat₀)
    (hg₀ : 0 ≤ g₀) :
    Rhat₀ < omaRate0 P₀ g₀ ↔ 0 < interferenceThreshold P₀ (targetSnr Rhat₀) g₀ := by
  rw [omaRate0_def, lt_logb_two_one_add_iff (mul_nonneg hP₀.le hg₀),
    interferenceThreshold_pos_iff hP₀ (targetSnr_pos hR₀), etaParam_def, div_lt_iff₀ hP₀]
  ring_nf

/-- Received SINR for decoding `x₁₁` (Section II-A, line 185). -/
def sinr11 (P₀ P₁ g₀ g₁ α : ℝ) : ℝ :=
  (α * P₁ * g₁) / (P₀ * g₀ + (1 - α) * P₁ * g₁ + 1)

/-- Received SINR for decoding `x₀` (Section II-A, line 188). -/
def sinr0 (P₀ P₁ g₀ g₁ α : ℝ) : ℝ :=
  (P₀ * g₀) / ((1 - α) * P₁ * g₁ + 1)

/-- Received SNR for decoding `x₁₂` (Section II-A, line 192). -/
def sinr12 (P₁ g₁ α : ℝ) : ℝ :=
  (1 - α) * P₁ * g₁

/-- Definition lemmas for SINRs. -/
theorem sinr11_def (P₀ P₁ g₀ g₁ α : ℝ) :
    sinr11 P₀ P₁ g₀ g₁ α = (α * P₁ * g₁) / (P₀ * g₀ + (1 - α) * P₁ * g₁ + 1) := by rfl

theorem sinr0_def (P₀ P₁ g₀ g₁ α : ℝ) :
    sinr0 P₀ P₁ g₀ g₁ α = (P₀ * g₀) / ((1 - α) * P₁ * g₁ + 1) := by rfl

theorem sinr12_def (P₁ g₁ α : ℝ) :
    sinr12 P₁ g₁ α = (1 - α) * P₁ * g₁ := by rfl

/-- Nonnegativity of `sinr11` for `0 ≤ α ≤ 1` and nonnegative parameters/gains. -/
theorem sinr11_nonneg {P₀ P₁ g₀ g₁ α : ℝ} (hP₀ : 0 ≤ P₀) (hP₁ : 0 ≤ P₁)
    (hg₀ : 0 ≤ g₀) (hg₁ : 0 ≤ g₁) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    0 ≤ sinr11 P₀ P₁ g₀ g₁ α := by
  rw [sinr11_def]
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα₁
  positivity

/-- Nonnegativity of `sinr0` for `α ≤ 1` and nonnegative parameters/gains. -/
theorem sinr0_nonneg {P₀ P₁ g₀ g₁ α : ℝ} (hP₀ : 0 ≤ P₀) (hP₁ : 0 ≤ P₁)
    (hg₀ : 0 ≤ g₀) (hg₁ : 0 ≤ g₁) (hα₁ : α ≤ 1) :
    0 ≤ sinr0 P₀ P₁ g₀ g₁ α := by
  rw [sinr0_def]
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα₁
  positivity

/-- Nonnegativity of `sinr12` for `α ≤ 1` and nonnegative `P₁, g₁`. -/
theorem sinr12_nonneg {P₁ g₁ α : ℝ} (hP₁ : 0 ≤ P₁) (hg₁ : 0 ≤ g₁) (hα₁ : α ≤ 1) :
    0 ≤ sinr12 P₁ g₁ α := by
  rw [sinr12_def]
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα₁
  positivity

/-- Achievable rate `R₀ = log₂(1 + γ₀)` of `U₀`. -/
def rate0 (P₀ P₁ g₀ g₁ α : ℝ) : ℝ := Real.logb 2 (1 + sinr0 P₀ P₁ g₀ g₁ α)

/-- Achievable rate `R₁₁ = log₂(1 + γ₁₁)` of stream `x₁₁`. -/
def rate11 (P₀ P₁ g₀ g₁ α : ℝ) : ℝ := Real.logb 2 (1 + sinr11 P₀ P₁ g₀ g₁ α)

/-- Achievable rate `R₁₂ = log₂(1 + γ₁₂)` of stream `x₁₂`. -/
def rate12 (P₁ g₁ α : ℝ) : ℝ := Real.logb 2 (1 + sinr12 P₁ g₁ α)

/-- Total achievable rate `R₁ = R₁₁ + R₁₂` of `U₁`. -/
def rate1 (P₀ P₁ g₀ g₁ α : ℝ) : ℝ := rate11 P₀ P₁ g₀ g₁ α + rate12 P₁ g₁ α

theorem rate0_def (P₀ P₁ g₀ g₁ α : ℝ) :
    rate0 P₀ P₁ g₀ g₁ α = Real.logb 2 (1 + sinr0 P₀ P₁ g₀ g₁ α) := by rfl

theorem rate11_def (P₀ P₁ g₀ g₁ α : ℝ) :
    rate11 P₀ P₁ g₀ g₁ α = Real.logb 2 (1 + sinr11 P₀ P₁ g₀ g₁ α) := by rfl

theorem rate12_def (P₁ g₁ α : ℝ) :
    rate12 P₁ g₁ α = Real.logb 2 (1 + sinr12 P₁ g₁ α) := by rfl

theorem rate1_def (P₀ P₁ g₀ g₁ α : ℝ) :
    rate1 P₀ P₁ g₀ g₁ α = rate11 P₀ P₁ g₀ g₁ α + rate12 P₁ g₁ α := by rfl

/-- Primary user QoS preservation (Section II-B, line 199): whenever `τ > 0` and
`γ₁₂ ≤ τ`, the primary user achieves at least its target rate `Rhat₀ ≤ R₀`. -/
theorem rate0_ge_target_of_sinr12_le_threshold {P₀ P₁ Rhat₀ g₀ g₁ α : ℝ}
    (hP₀ : 0 < P₀) (hP₁ : 0 ≤ P₁) (hR₀ : 0 < Rhat₀) (hg₀ : 0 ≤ g₀) (hg₁ : 0 ≤ g₁)
    (hα₁ : α ≤ 1)
    (hτ : 0 < interferenceThreshold P₀ (targetSnr Rhat₀) g₀)
    (hγ : sinr12 P₁ g₁ α ≤ interferenceThreshold P₀ (targetSnr Rhat₀) g₀) :
    Rhat₀ ≤ rate0 P₀ P₁ g₀ g₁ α := by
  have hε₀ : 0 < targetSnr Rhat₀ := targetSnr_pos hR₀
  rw [rate0_def, le_logb_two_one_add_iff (sinr0_nonneg hP₀.le hP₁ hg₀ hg₁ hα₁)]
  rw [sinr0_def, le_div_iff₀
    (by have := sinr12_nonneg hP₁ hg₁ hα₁; rw [sinr12_def] at this; linarith)]
  have h1τ : 1 + interferenceThreshold P₀ (targetSnr Rhat₀) g₀ = P₀ * g₀ / targetSnr Rhat₀ :=
    one_add_interferenceThreshold_of_pos hτ
  have hden : (1 - α) * P₁ * g₁ + 1 ≤ P₀ * g₀ / targetSnr Rhat₀ := by
    rw [sinr12_def] at hγ
    linarith
  have hmul := mul_le_mul_of_nonneg_left hden hε₀.le
  rwa [mul_div_cancel₀ _ hε₀.ne'] at hmul

/-! ### Adaptive Rate Splitting Strategy (Cases I–III) -/

/-- Achievable rate of `U₁` in Case I (Eq. (3)): `log₂(1 + P₁ g₁)`. -/
def rateCaseI (P₁ g₁ : ℝ) : ℝ := Real.logb 2 (1 + P₁ * g₁)

/-- Achievable rate of `U₁` in Case II (Eq. (4)). -/
def rateCaseII (P₀ P₁ ε₀ g₀ g₁ : ℝ) : ℝ :=
  Real.logb 2
      (1 + (P₁ * g₁ - interferenceThreshold P₀ ε₀ g₀) /
        (P₀ * g₀ + interferenceThreshold P₀ ε₀ g₀ + 1)) +
    Real.logb 2 (1 + interferenceThreshold P₀ ε₀ g₀)

/-- Achievable rate of `U₁` in Case III (Eq. (5)): `log₂(1 + P₁ g₁ / (P₀ g₀ + 1))`. -/
def rateCaseIII (P₀ P₁ g₀ g₁ : ℝ) : ℝ := Real.logb 2 (1 + P₁ * g₁ / (P₀ * g₀ + 1))

theorem rateCaseI_def (P₁ g₁ : ℝ) : rateCaseI P₁ g₁ = Real.logb 2 (1 + P₁ * g₁) := by rfl

theorem rateCaseII_def (P₀ P₁ ε₀ g₀ g₁ : ℝ) :
    rateCaseII P₀ P₁ ε₀ g₀ g₁ =
      Real.logb 2
          (1 + (P₁ * g₁ - interferenceThreshold P₀ ε₀ g₀) /
            (P₀ * g₀ + interferenceThreshold P₀ ε₀ g₀ + 1)) +
        Real.logb 2 (1 + interferenceThreshold P₀ ε₀ g₀) := by rfl

theorem rateCaseIII_def (P₀ P₁ g₀ g₁ : ℝ) :
    rateCaseIII P₀ P₁ g₀ g₁ = Real.logb 2 (1 + P₁ * g₁ / (P₀ * g₀ + 1)) := by rfl

/-- Adaptive power allocation factor `α` of the proposed RS strategy:
`0` in Case I, `1 - τ / (P₁ g₁)` in Case II, and `1` in Case III. -/
def rsAlpha (P₀ P₁ ε₀ g₀ g₁ : ℝ) : ℝ :=
  if 0 < interferenceThreshold P₀ ε₀ g₀ then
    if P₁ * g₁ ≤ interferenceThreshold P₀ ε₀ g₀ then 0
    else 1 - interferenceThreshold P₀ ε₀ g₀ / (P₁ * g₁)
  else 1

theorem rsAlpha_def (P₀ P₁ ε₀ g₀ g₁ : ℝ) :
    rsAlpha P₀ P₁ ε₀ g₀ g₁ =
      if 0 < interferenceThreshold P₀ ε₀ g₀ then
        if P₁ * g₁ ≤ interferenceThreshold P₀ ε₀ g₀ then 0
        else 1 - interferenceThreshold P₀ ε₀ g₀ / (P₁ * g₁)
      else 1 := by rfl

/-- Total achievable rate `R₁` under the adaptive RS power allocation `rsAlpha`. -/
def rsAchievableRate1 (P₀ P₁ ε₀ g₀ g₁ : ℝ) : ℝ :=
  rate1 P₀ P₁ g₀ g₁ (rsAlpha P₀ P₁ ε₀ g₀ g₁)

theorem rsAchievableRate1_def (P₀ P₁ ε₀ g₀ g₁ : ℝ) :
    rsAchievableRate1 P₀ P₁ ε₀ g₀ g₁ = rate1 P₀ P₁ g₀ g₁ (rsAlpha P₀ P₁ ε₀ g₀ g₁) := by rfl

/-- `0 ≤ rsAlpha`. -/
theorem rsAlpha_nonneg (P₀ P₁ ε₀ g₀ g₁ : ℝ) :
    0 ≤ rsAlpha P₀ P₁ ε₀ g₀ g₁ := by
  rw [rsAlpha_def]
  split_ifs with hτ hle
  · exact le_rfl
  · have hgt : interferenceThreshold P₀ ε₀ g₀ < P₁ * g₁ := not_le.mp hle
    have hpos : 0 < P₁ * g₁ := hτ.trans hgt
    rw [sub_nonneg, div_le_one hpos]
    exact hgt.le
  · exact zero_le_one

/-- `rsAlpha ≤ 1`. -/
theorem rsAlpha_le_one (P₀ P₁ ε₀ g₀ g₁ : ℝ) :
    rsAlpha P₀ P₁ ε₀ g₀ g₁ ≤ 1 := by
  rw [rsAlpha_def]
  split_ifs with hτ hle
  · exact zero_le_one
  · have hgt : interferenceThreshold P₀ ε₀ g₀ < P₁ * g₁ := not_le.mp hle
    have hpos : 0 < P₁ * g₁ := hτ.trans hgt
    rw [sub_le_self_iff]
    exact div_nonneg hτ.le hpos.le
  · exact le_rfl

/-- In Cases I and II (`τ > 0`), `sinr12` under `rsAlpha` never exceeds `τ`. -/
theorem sinr12_rsAlpha_le_threshold {P₀ P₁ ε₀ g₀ g₁ : ℝ}
    (hτ : 0 < interferenceThreshold P₀ ε₀ g₀) :
    sinr12 P₁ g₁ (rsAlpha P₀ P₁ ε₀ g₀ g₁) ≤ interferenceThreshold P₀ ε₀ g₀ := by
  rw [sinr12_def, rsAlpha_def, ite_eq_left hτ]
  split_ifs with hle
  · simpa using hle
  · have hgt : interferenceThreshold P₀ ε₀ g₀ < P₁ * g₁ := not_le.mp hle
    have hpos : 0 < P₁ * g₁ := hτ.trans hgt
    have heq : (1 - (1 - interferenceThreshold P₀ ε₀ g₀ / (P₁ * g₁))) * P₁ * g₁ =
        interferenceThreshold P₀ ε₀ g₀ := by
      calc
        (1 - (1 - interferenceThreshold P₀ ε₀ g₀ / (P₁ * g₁))) * P₁ * g₁
            = interferenceThreshold P₀ ε₀ g₀ / (P₁ * g₁) * (P₁ * g₁) := by ring
        _ = interferenceThreshold P₀ ε₀ g₀ := div_mul_cancel₀ _ hpos.ne'
    rw [heq]

/-- Whenever `τ > 0` (i.e., `U₀` succeeds in OMA), `U₀` achieves its target rate under `rsAlpha`. -/
theorem rate0_rsAlpha_ge_target {P₀ P₁ Rhat₀ g₀ g₁ : ℝ}
    (hP₀ : 0 < P₀) (hP₁ : 0 ≤ P₁) (hR₀ : 0 < Rhat₀) (hg₀ : 0 ≤ g₀) (hg₁ : 0 ≤ g₁)
    (hτ : 0 < interferenceThreshold P₀ (targetSnr Rhat₀) g₀) :
    Rhat₀ ≤ rate0 P₀ P₁ g₀ g₁ (rsAlpha P₀ P₁ (targetSnr Rhat₀) g₀ g₁) :=
  rate0_ge_target_of_sinr12_le_threshold hP₀ hP₁ hR₀ hg₀ hg₁
    (rsAlpha_le_one P₀ P₁ (targetSnr Rhat₀) g₀ g₁) hτ
    (sinr12_rsAlpha_le_threshold hτ)

/-- In Case III (`τ = 0`), `rsAlpha = 1` eliminates interference from `U₁`, so `rate0` coincides
with the OMA rate `omaRate0 P₀ g₀`. -/
theorem rate0_rsAlpha_eq_oma_of_threshold_eq_zero {P₀ P₁ Rhat₀ g₀ g₁ : ℝ}
    (hτ : interferenceThreshold P₀ (targetSnr Rhat₀) g₀ = 0) :
    rate0 P₀ P₁ g₀ g₁ (rsAlpha P₀ P₁ (targetSnr Rhat₀) g₀ g₁) = omaRate0 P₀ g₀ := by
  rw [rate0_def, sinr0_def, rsAlpha_def, ite_eq_right (by linarith), omaRate0_def]
  simp only [sub_self, zero_mul, zero_add, div_one]

/-- Primary user outage equivalence (`RS_CR_NOMA-arxiv.tex:170, 177, 198, 228`): under the
proposed RS power allocation `rsAlpha`, `U₀` experiences an outage (`R₀ < Rhat₀`) if and only if
it experiences an outage in OMA (`log₂(1 + P₀ g₀) < Rhat₀`). -/
theorem rate0_rsAlpha_lt_target_iff_omaRate0_lt {P₀ P₁ Rhat₀ g₀ g₁ : ℝ}
    (hP₀ : 0 < P₀) (hP₁ : 0 ≤ P₁) (hR₀ : 0 < Rhat₀) (hg₀ : 0 ≤ g₀) (hg₁ : 0 ≤ g₁) :
    rate0 P₀ P₁ g₀ g₁ (rsAlpha P₀ P₁ (targetSnr Rhat₀) g₀ g₁) < Rhat₀ ↔
      omaRate0 P₀ g₀ < Rhat₀ := by
  by_cases hτ : 0 < interferenceThreshold P₀ (targetSnr Rhat₀) g₀
  · have hr0 := rate0_rsAlpha_ge_target hP₀ hP₁ hR₀ hg₀ hg₁ hτ
    have homa := (omaRate0_gt_iff_threshold_pos hP₀ hR₀ hg₀).mpr hτ
    exact ⟨fun h ↦ absurd h (not_lt.mpr hr0), fun h ↦ absurd h (not_lt.mpr homa.le)⟩
  · have hτ0 : interferenceThreshold P₀ (targetSnr Rhat₀) g₀ = 0 :=
      le_antisymm (not_lt.mp hτ) (interferenceThreshold_nonneg _ _ _)
    rw [rate0_rsAlpha_eq_oma_of_threshold_eq_zero hτ0]

/-- In Case I (`τ > 0` and `P₁ g₁ ≤ τ`), `rsAchievableRate1 = rateCaseI`. -/
theorem rsAchievableRate1_eq_caseI {P₀ P₁ ε₀ g₀ g₁ : ℝ}
    (hτ : 0 < interferenceThreshold P₀ ε₀ g₀)
    (hle : P₁ * g₁ ≤ interferenceThreshold P₀ ε₀ g₀) :
    rsAchievableRate1 P₀ P₁ ε₀ g₀ g₁ = rateCaseI P₁ g₁ := by
  rw [rsAchievableRate1_def, rate1_def, rsAlpha_def, ite_eq_left hτ, ite_eq_left hle]
  simp [rate11_def, rate12_def, sinr11_def, sinr12_def, rateCaseI_def]

/-- In Case II (`τ > 0` and `P₁ g₁ > τ`), `rsAchievableRate1 = rateCaseII`. -/
theorem rsAchievableRate1_eq_caseII {P₀ P₁ ε₀ g₀ g₁ : ℝ}
    (hτ : 0 < interferenceThreshold P₀ ε₀ g₀)
    (hgt : interferenceThreshold P₀ ε₀ g₀ < P₁ * g₁) :
    rsAchievableRate1 P₀ P₁ ε₀ g₀ g₁ = rateCaseII P₀ P₁ ε₀ g₀ g₁ := by
  have hpos : 0 < P₁ * g₁ := hτ.trans hgt
  rw [rsAchievableRate1_def, rate1_def, rsAlpha_def,
    ite_eq_left hτ, ite_eq_right hgt.not_ge]
  rw [rate11_def, rate12_def, sinr11_def, sinr12_def, rateCaseII_def]
  have h1 : (1 - (1 - interferenceThreshold P₀ ε₀ g₀ / (P₁ * g₁))) * P₁ * g₁ =
      interferenceThreshold P₀ ε₀ g₀ := by
    calc
      (1 - (1 - interferenceThreshold P₀ ε₀ g₀ / (P₁ * g₁))) * P₁ * g₁
          = interferenceThreshold P₀ ε₀ g₀ / (P₁ * g₁) * (P₁ * g₁) := by ring
      _ = interferenceThreshold P₀ ε₀ g₀ := div_mul_cancel₀ _ hpos.ne'
  have h2 : (1 - interferenceThreshold P₀ ε₀ g₀ / (P₁ * g₁)) * P₁ * g₁ =
      P₁ * g₁ - interferenceThreshold P₀ ε₀ g₀ := by
    calc
      (1 - interferenceThreshold P₀ ε₀ g₀ / (P₁ * g₁)) * P₁ * g₁
          = P₁ * g₁ - interferenceThreshold P₀ ε₀ g₀ / (P₁ * g₁) * (P₁ * g₁) := by ring
      _ = P₁ * g₁ - interferenceThreshold P₀ ε₀ g₀ := by rw [div_mul_cancel₀ _ hpos.ne']
  rw [h1, h2]

/-- In Case III (`τ = 0`), `rsAchievableRate1 = rateCaseIII`. -/
theorem rsAchievableRate1_eq_caseIII {P₀ P₁ ε₀ g₀ g₁ : ℝ}
    (hτ : interferenceThreshold P₀ ε₀ g₀ = 0) :
    rsAchievableRate1 P₀ P₁ ε₀ g₀ g₁ = rateCaseIII P₀ P₁ g₀ g₁ := by
  rw [rsAchievableRate1_def, rate1_def, rsAlpha_def, ite_eq_right (by linarith)]
  simp [rate11_def, rate12_def, sinr11_def, sinr12_def, rateCaseIII_def]

/-- Simplified closed-form identity for `rateCaseII` in Case II (`τ > 0`, `P₁ g₁ > τ`,
`0 ≤ g₀`): `R^(II) = log₂((1 + P₀ g₀ + P₁ g₁) / (1 + ε₀))`. -/
theorem rateCaseII_eq_logb_joint {P₀ P₁ ε₀ g₀ g₁ : ℝ} (hP₀ : 0 < P₀) (hε₀ : 0 < ε₀)
    (hg₀ : 0 ≤ g₀) (hτ : 0 < interferenceThreshold P₀ ε₀ g₀)
    (hgt : interferenceThreshold P₀ ε₀ g₀ < P₁ * g₁) :
    rateCaseII P₀ P₁ ε₀ g₀ g₁ = Real.logb 2 ((1 + P₀ * g₀ + P₁ * g₁) / (1 + ε₀)) := by
  set τ := interferenceThreshold P₀ ε₀ g₀
  have h1τ : 1 + τ = P₀ * g₀ / ε₀ := one_add_interferenceThreshold_of_pos hτ
  have h1τ_pos : 0 < 1 + τ := by linarith
  have hden_pos : 0 < P₀ * g₀ + τ + 1 := by linarith [mul_nonneg hP₀.le hg₀]
  have hnum_pos : 0 < P₀ * g₀ + P₁ * g₁ + 1 := by linarith [mul_nonneg hP₀.le hg₀, hτ.trans hgt]
  have harg1_eq :
      1 + (P₁ * g₁ - τ) / (P₀ * g₀ + τ + 1) = (P₀ * g₀ + P₁ * g₁ + 1) / (P₀ * g₀ + τ + 1) := by
    field_simp [hden_pos.ne']
    ring
  have hden_eq : P₀ * g₀ + τ + 1 = (1 + ε₀) * (1 + τ) := by
    have hPg : P₀ * g₀ = ε₀ * (1 + τ) := by rw [h1τ]; field_simp [hε₀.ne']
    linarith
  rw [rateCaseII_def, harg1_eq, ← Real.logb_mul (div_pos hnum_pos hden_pos).ne' h1τ_pos.ne']
  congr 1
  rw [hden_eq]
  have h1ε : 1 + ε₀ ≠ 0 := by linarith
  field_simp [h1ε, h1τ_pos.ne']
  ring

/-- Auxiliary identity for general `α ∈ [0, 1]`:
`rate1 α = log₂((1 + P₀ g₀ + P₁ g₁) * ((1 + γ₁₂(α)) / (P₀ g₀ + γ₁₂(α) + 1)))`. -/
theorem rate1_eq_logb_joint {P₀ P₁ g₀ g₁ α : ℝ} (hP₀ : 0 ≤ P₀) (hP₁ : 0 ≤ P₁)
    (hg₀ : 0 ≤ g₀) (hg₁ : 0 ≤ g₁) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    rate1 P₀ P₁ g₀ g₁ α =
      Real.logb 2 ((1 + P₀ * g₀ + P₁ * g₁) *
        ((1 + sinr12 P₁ g₁ α) / (P₀ * g₀ + sinr12 P₁ g₁ α + 1))) := by
  have hγ12 : 0 ≤ sinr12 P₁ g₁ α := sinr12_nonneg hP₁ hg₁ hα₁
  have hden1 : 0 < P₀ * g₀ + sinr12 P₁ g₁ α + 1 := by linarith [mul_nonneg hP₀ hg₀]
  have harg1 : 1 + sinr11 P₀ P₁ g₀ g₁ α =
      (P₀ * g₀ + P₁ * g₁ + 1) / (P₀ * g₀ + sinr12 P₁ g₁ α + 1) := by
    rw [sinr11_def, sinr12_def]
    have hsum : α * P₁ * g₁ + (1 - α) * P₁ * g₁ = P₁ * g₁ := by ring
    field_simp [hden1.ne']
    linarith
  have hpos1 : 0 < 1 + sinr11 P₀ P₁ g₀ g₁ α := by
    linarith [sinr11_nonneg hP₀ hP₁ hg₀ hg₁ hα₀ hα₁]
  have hpos2 : 0 < 1 + sinr12 P₁ g₁ α := by linarith
  rw [rate1_def, rate11_def, rate12_def, ← Real.logb_mul hpos1.ne' hpos2.ne', harg1]
  congr 1
  ring

/-- Optimality of `rsAlpha` for `rate12` (Section II-B, lines 204-215):
when `τ > 0`, among all `α ∈ [0, 1]` satisfying `sinr12 P₁ g₁ α ≤ τ`, `rsAlpha` maximizes
`rate12`. -/
theorem rsAlpha_maximizes_rate12 {P₀ P₁ ε₀ g₀ g₁ α : ℝ} (hP₁ : 0 ≤ P₁) (hg₁ : 0 ≤ g₁)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hτ : 0 < interferenceThreshold P₀ ε₀ g₀)
    (hγ : sinr12 P₁ g₁ α ≤ interferenceThreshold P₀ ε₀ g₀) :
    rate12 P₁ g₁ α ≤ rate12 P₁ g₁ (rsAlpha P₀ P₁ ε₀ g₀ g₁) := by
  have hpos1 : 0 < 1 + sinr12 P₁ g₁ α := by linarith [sinr12_nonneg hP₁ hg₁ hα₁]
  rw [rate12_def, rate12_def]
  apply Real.logb_le_logb_of_le (by norm_num) hpos1
  rw [add_le_add_iff_left, rsAlpha_def, ite_eq_left hτ]
  split_ifs with hle
  · rw [sinr12_def, sinr12_def, sub_zero, one_mul]
    have h1α : 1 - α ≤ 1 := by linarith
    calc
      (1 - α) * P₁ * g₁ = (1 - α) * (P₁ * g₁) := by ring
      _ ≤ 1 * (P₁ * g₁) := mul_le_mul_of_nonneg_right h1α (mul_nonneg hP₁ hg₁)
      _ = P₁ * g₁ := one_mul _
  · have hgt : interferenceThreshold P₀ ε₀ g₀ < P₁ * g₁ := not_le.mp hle
    have hpos : 0 < P₁ * g₁ := hτ.trans hgt
    have heq : sinr12 P₁ g₁ (1 - interferenceThreshold P₀ ε₀ g₀ / (P₁ * g₁)) =
        interferenceThreshold P₀ ε₀ g₀ := by
      rw [sinr12_def]
      calc
        (1 - (1 - interferenceThreshold P₀ ε₀ g₀ / (P₁ * g₁))) * P₁ * g₁
            = interferenceThreshold P₀ ε₀ g₀ / (P₁ * g₁) * (P₁ * g₁) := by ring
        _ = interferenceThreshold P₀ ε₀ g₀ := div_mul_cancel₀ _ hpos.ne'
    rwa [heq]

/-- Optimality of `rsAlpha` for total achievable rate `rate1` (Section II-B, line 198):
when `τ > 0`, among all `α ∈ [0, 1]` satisfying `sinr12 P₁ g₁ α ≤ τ`, `rsAlpha` maximizes
the total secondary rate `rate1`. -/
theorem rsAlpha_maximizes_rate1 {P₀ P₁ ε₀ g₀ g₁ α : ℝ} (hP₀ : 0 ≤ P₀) (hP₁ : 0 ≤ P₁)
    (hg₀ : 0 ≤ g₀) (hg₁ : 0 ≤ g₁) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hτ : 0 < interferenceThreshold P₀ ε₀ g₀)
    (hγ : sinr12 P₁ g₁ α ≤ interferenceThreshold P₀ ε₀ g₀) :
    rate1 P₀ P₁ g₀ g₁ α ≤ rsAchievableRate1 P₀ P₁ ε₀ g₀ g₁ := by
  have hα_rs₀ : 0 ≤ rsAlpha P₀ P₁ ε₀ g₀ g₁ := rsAlpha_nonneg P₀ P₁ ε₀ g₀ g₁
  have hα_rs₁ : rsAlpha P₀ P₁ ε₀ g₀ g₁ ≤ 1 := rsAlpha_le_one P₀ P₁ ε₀ g₀ g₁
  rw [rsAchievableRate1_def,
    rate1_eq_logb_joint hP₀ hP₁ hg₀ hg₁ hα₀ hα₁,
    rate1_eq_logb_joint hP₀ hP₁ hg₀ hg₁ hα_rs₀ hα_rs₁]
  set γ₁ := sinr12 P₁ g₁ α
  set γ₂ := sinr12 P₁ g₁ (rsAlpha P₀ P₁ ε₀ g₀ g₁)
  have hγ₁_nn : 0 ≤ γ₁ := sinr12_nonneg hP₁ hg₁ hα₁
  have hγ₂_nn : 0 ≤ γ₂ := sinr12_nonneg hP₁ hg₁ hα_rs₁
  have hγ_le : γ₁ ≤ γ₂ := by
    have hlog := rsAlpha_maximizes_rate12 hP₁ hg₁ hα₀ hα₁ hτ hγ
    rw [rate12_def, rate12_def, Real.logb_le_logb (by norm_num) (by linarith) (by linarith)] at hlog
    linarith
  have hden₁ : 0 < P₀ * g₀ + γ₁ + 1 := by linarith [mul_nonneg hP₀ hg₀]
  have hden₂ : 0 < P₀ * g₀ + γ₂ + 1 := by linarith [mul_nonneg hP₀ hg₀]
  have htot_pos : 0 < 1 + P₀ * g₀ + P₁ * g₁ := by
    linarith [mul_nonneg hP₀ hg₀, mul_nonneg hP₁ hg₁]
  have hpos_lhs : 0 < (1 + P₀ * g₀ + P₁ * g₁) * ((1 + γ₁) / (P₀ * g₀ + γ₁ + 1)) :=
    mul_pos htot_pos (div_pos (by linarith) hden₁)
  apply Real.logb_le_logb_of_le (by norm_num) hpos_lhs
  apply mul_le_mul_of_nonneg_left _ htot_pos.le
  rw [div_le_div_iff₀ hden₁ hden₂]
  nlinarith [mul_nonneg hP₀ hg₀]

/-- In Case II, decoding failure of `x₁₁` (`R₁₁ < Rhat₁ - Rhat₁₂` with `Rhat₁₂ = log₂(1 + τ)`)
is equivalent to `R^(II) < Rhat₁` (Section II-B, line 216). -/
theorem rate11_lt_sub_rate12_iff {P₀ P₁ ε₀ Rhat₁ g₀ g₁ : ℝ} :
    Real.logb 2
        (1 + (P₁ * g₁ - interferenceThreshold P₀ ε₀ g₀) /
          (P₀ * g₀ + interferenceThreshold P₀ ε₀ g₀ + 1)) <
      Rhat₁ - Real.logb 2 (1 + interferenceThreshold P₀ ε₀ g₀) ↔
      rateCaseII P₀ P₁ ε₀ g₀ g₁ < Rhat₁ := by
  rw [rateCaseII_def, lt_sub_iff_add_lt]

end Papers.arxiv_2204_06157

end

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Yue, Sotiris A. Tegos, Panagiotis D.
   Diamantoulakis, Zheng Ma, George K. Karagiannidis, "On the Ergodic Rate of Cognitive Radio
   Inspired Uplink Multiple Access", arXiv:2204.05825 (v3), https://arxiv.org/abs/2204.05825.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.MonotonePushforward
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Distributions.Exponential

import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Cognitive Radio Inspired Uplink Multiple Access: System Model and Pointwise Rate Analysis

Formalizes Section II and the pointwise baseline definitions of Section IV of
Yue, Tegos, Diamantoulakis, Ma, and Karagiannidis (`arXiv:2204.05825v3`):

* The large-scale path-loss coefficient `l_i = (d_i / d_0)^(-u)`, instantaneous received SNR
  `γ_i = γ_{0i} l_i ‖h_i‖^2`, exponential SNR rate `λ_i = (γ_{0i} l_i)^(-1)`, canonical circularly
  symmetric Rayleigh fading law `ProbabilityTheory.stdComplexGaussianMeasure` on `ℂ` (aliased as
  `rayleighChannelMeasure`), and scaling of `Exp(1)` to `Exp(λ_i)`.
* The cognitive-radio-inspired RSMA protocol (`CR-RSMA`): complex baseband received signal,
  adaptive power allocation factor `α`, primary-user (PU) QoS guarantee, and the exact
  three-regime PU and secondary-user (SU) rate identities.
* The cognitive-radio-inspired SIC protocol (`CR-SIC`): complex baseband received signal (and
  its specialization from `CR-RSMA`), power allocation factor `c`, rate-maximizing adaptive
  decoding order `F`, PU QoS guarantee, optimality of `F` at and above the PU threshold, and
  pointwise baseline comparisons (`CSI` and `QoS`).

## Main declarations

* `Papers.arxiv_2204_05825.pathLoss`, `Papers.arxiv_2204_05825.receivedSnr`,
  `Papers.arxiv_2204_05825.snrRate`, `Papers.arxiv_2204_05825.sinrThreshold`,
  `Papers.arxiv_2204_05825.rayleighChannelMeasure`,
  `Papers.arxiv_2204_05825.map_normSq_rayleighChannelMeasure`,
  `Papers.arxiv_2204_05825.map_mul_expMeasure_one`,
  `Papers.arxiv_2204_05825.map_snrScale_expMeasure_one`,
  `Papers.arxiv_2204_05825.map_receivedSnr_of_normSq_eq_expMeasure_one`,
  `Papers.arxiv_2204_05825.map_receivedSnr_rayleighChannelMeasure`.
* `Papers.arxiv_2204_05825.rsmaReceivedSignal`, `Papers.arxiv_2204_05825.rsmaAlpha`,
  `Papers.arxiv_2204_05825.puRateRSMA`, `Papers.arxiv_2204_05825.suRateRSMA`,
  `Papers.arxiv_2204_05825.puRateRSMA_ge_target`,
  `Papers.arxiv_2204_05825.puRateRSMA_eq_target_of_mid`,
  `Papers.arxiv_2204_05825.puRateRSMA_eq_piecewise`,
  `Papers.arxiv_2204_05825.suRateRSMA_eq_piecewise`.
* `Papers.arxiv_2204_05825.sicReceivedSignal`, `Papers.arxiv_2204_05825.DecodingOrder`,
  `Papers.arxiv_2204_05825.sicPowerFactor`, `Papers.arxiv_2204_05825.sicDecodingOrder`,
  `Papers.arxiv_2204_05825.suRateSIC`, `Papers.arxiv_2204_05825.puRateSIC`,
  `Papers.arxiv_2204_05825.puRateSIC_ge_target`,
  `Papers.arxiv_2204_05825.suRateSIC_eq_max_of_ge`.
* `Papers.arxiv_2204_05825.suRateCSI`, `Papers.arxiv_2204_05825.suRateQoS`,
  `Papers.arxiv_2204_05825.suRateCSI_le_suRateSIC`,
  `Papers.arxiv_2204_05825.suRateCSI_lt_suRateSIC_of_ge`,
  `Papers.arxiv_2204_05825.suRateQoS_le_suRateSIC`,
  `Papers.arxiv_2204_05825.suRateSIC_le_suRateRSMA`,
  `Papers.arxiv_2204_05825.suRateSIC_lt_suRateRSMA_iff`.

## Source correspondence

* `ergodic.tex` (`arXiv:2204.05825v3`):
  - Section II (`eq. (1)–(6)`, , , ,
    , `Fig. 1(a)`): `receivedSnr`, `pathLoss`, `snrRate`,
    `rayleighChannelMeasure`, `map_normSq_rayleighChannelMeasure`, `map_mul_expMeasure_one`,
    `map_snrScale_expMeasure_one`, `map_receivedSnr_of_normSq_eq_expMeasure_one`,
    `rsmaReceivedSignal`, `rsmaAlpha`, `puRateRSMA`, `puRateRSMA_eq_piecewise`,
    `sinrThreshold`, `suRateRSMA`.
  - Section II-B (`eq. (7)–(9)`, , , `Fig. 1(b)`):
    `sicReceivedSignal`, `sicPowerFactor`, `DecodingOrder`, `sicDecodingOrder`, `suRateSIC`,
    `puRateSIC`.
  - Section IV (`CSI` and `QoS` baselines): `suRateCSI`, `suRateQoS`,
    `suRateCSI_lt_suRateSIC_of_ge`.

## Formalization notes

None in the system-model definitions; see `Papers/arxiv_2204_05825/README.md`
(`## Formalization Notes`) for Theorem 1, Theorem 2, and the closed-endpoint wording in
Proposition 1.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_05825

open MeasureTheory ProbabilityTheory Set

section ChannelAndParameters

/-- Large-scale path-loss coefficient `l_i = (d_i / d_0) ^ (-u)` relative to reference distance
`d_0` and path-loss exponent `u`. -/
@[nolint defsWithUnderscore]
def pathLoss (d0 u d : ℝ) : ℝ :=
  (d / d0) ^ (-u)

/-- Definitional unfolding lemma for `pathLoss`. -/
lemma pathLoss_def (d0 u d : ℝ) : pathLoss d0 u d = (d / d0) ^ (-u) :=
  pathLoss.eq_1 d0 u d

/-- Strict positivity of `pathLoss` when `0 < d0` and `0 < d`. -/
lemma pathLoss_pos {d0 d : ℝ} (hd0 : 0 < d0) (hd : 0 < d) (u : ℝ) :
    0 < pathLoss d0 u d := by
  rw [pathLoss_def]
  exact Real.rpow_pos_of_pos (div_pos hd hd0) (-u)

/-- Exponential rate parameter `λ_i = (γ_{0i} * l_i)⁻¹` of the received SNR `γ_i`. -/
@[nolint defsWithUnderscore]
def snrRate (γ0 l : ℝ) : ℝ :=
  (γ0 * l)⁻¹

/-- Definitional unfolding lemma for `snrRate`. -/
lemma snrRate_def (γ0 l : ℝ) : snrRate γ0 l = (γ0 * l)⁻¹ :=
  snrRate.eq_1 γ0 l

/-- Strict positivity of `snrRate` when `0 < γ0` and `0 < l`. -/
lemma snrRate_pos {γ0 l : ℝ} (hγ0 : 0 < γ0) (hl : 0 < l) : 0 < snrRate γ0 l := by
  rw [snrRate_def]
  exact inv_pos.mpr (mul_pos hγ0 hl)

/-- SINR threshold `θ_i = 2 ^ (R_{i,th} / B) - 1` associated with target rate `R_{i,th}` and
bandwidth `B`. -/
@[nolint defsWithUnderscore]
def sinrThreshold (B Rth : ℝ) : ℝ :=
  (2 : ℝ) ^ (Rth / B) - 1

/-- Definitional unfolding lemma for `sinrThreshold`. -/
lemma sinrThreshold_def (B Rth : ℝ) : sinrThreshold B Rth = (2 : ℝ) ^ (Rth / B) - 1 :=
  sinrThreshold.eq_1 B Rth

/-- Strict positivity of `sinrThreshold` when `0 < B` and `0 < Rth`. -/
lemma sinrThreshold_pos {B Rth : ℝ} (hB : 0 < B) (hR : 0 < Rth) :
    0 < sinrThreshold B Rth := by
  rw [sinrThreshold_def]
  exact sub_pos.mpr (Real.one_lt_rpow (by norm_num) (div_pos hR hB))

/-- Target rate recovery `B * log₂(1 + sinrThreshold B Rth) = Rth` for nonzero `B`. -/
lemma mul_logb_one_add_sinrThreshold {B : ℝ} (hB : B ≠ 0) (Rth : ℝ) :
    B * Real.logb 2 (1 + sinrThreshold B Rth) = Rth := by
  rw [sinrThreshold_def, add_sub_cancel, Real.logb_rpow (by norm_num) (by norm_num),
    mul_div_cancel₀ Rth hB]

/-- Scaling a unit exponential random variable `|h_i|² ~ Exp(1)` by a positive gain `c > 0`
yields `Exp(c⁻¹)`. -/
theorem map_mul_expMeasure_one {c : ℝ} (hc : 0 < c) :
    Measure.map (fun x : ℝ ↦ c * x) (ProbabilityTheory.expMeasure 1) =
      ProbabilityTheory.expMeasure c⁻¹ := by
  simpa [one_div] using TauCeti.Probability.expMeasure_map_const_mul (r := 1) hc

/-- Instantaneous received SNR `γ_i = γ_{0i} * l_i * ‖h_i‖ ^ 2` at the base station from complex
Rayleigh fading coefficient `h_i : ℂ`, reference SNR `γ_{0i}`, and path-loss factor `l_i`. -/
@[nolint defsWithUnderscore]
def receivedSnr (γ0 l : ℝ) (h : ℂ) : ℝ :=
  γ0 * l * ‖h‖ ^ 2

/-- Definitional unfolding lemma for `receivedSnr`. -/
lemma receivedSnr_def (γ0 l : ℝ) (h : ℂ) :
    receivedSnr γ0 l h = γ0 * l * ‖h‖ ^ 2 :=
  receivedSnr.eq_1 γ0 l h

/-- Nonnegativity of `receivedSnr` when `0 ≤ γ0` and `0 ≤ l`. -/
lemma receivedSnr_nonneg {γ0 l : ℝ} (hγ0 : 0 ≤ γ0) (hl : 0 ≤ l) (h : ℂ) :
    0 ≤ receivedSnr γ0 l h := by
  rw [receivedSnr_def]
  positivity

/-- Under unit-rate exponential channel power gain `‖h_i‖² ~ Exp(1)`, scaling by `γ0 * l > 0`
yields `Exp(snrRate γ0 l)`. -/
theorem map_snrScale_expMeasure_one {γ0 l : ℝ} (hγ0 : 0 < γ0) (hl : 0 < l) :
    Measure.map (fun x : ℝ ↦ γ0 * l * x) (ProbabilityTheory.expMeasure 1) =
      ProbabilityTheory.expMeasure (snrRate γ0 l) := by
  rw [snrRate_def]
  exact map_mul_expMeasure_one (mul_pos hγ0 hl)

/-- Canonical Rayleigh fading channel measure on `ℂ`: standard circularly symmetric complex
Gaussian law `CN(0, 1)` (`ProbabilityTheory.stdComplexGaussianMeasure`). -/
@[nolint defsWithUnderscore]
abbrev rayleighChannelMeasure : Measure ℂ :=
  ProbabilityTheory.stdComplexGaussianMeasure

/-- Definitional unfolding lemma for `rayleighChannelMeasure`. -/
lemma rayleighChannelMeasure_def :
    rayleighChannelMeasure = ProbabilityTheory.stdComplexGaussianMeasure :=
  rfl

/-- Under `rayleighChannelMeasure`, the squared channel magnitude `‖h‖ ^ 2` follows the
unit-rate exponential distribution `Exp(1)`. -/
theorem map_normSq_rayleighChannelMeasure :
    Measure.map (fun h : ℂ ↦ ‖h‖ ^ 2) rayleighChannelMeasure =
      ProbabilityTheory.expMeasure 1 :=
  ProbabilityTheory.map_norm_sq_stdComplexGaussianMeasure

/-- Whenever a complex channel coefficient `h : ℂ` satisfies `‖h‖ ^ 2 ~ Exp(1)`, the
instantaneous received SNR `receivedSnr γ0 l h = γ0 * l * ‖h‖ ^ 2` (`0 < γ0`, `0 < l`) follows
`Exp(snrRate γ0 l)`. -/
theorem map_receivedSnr_of_normSq_eq_expMeasure_one {γ0 l : ℝ} (hγ0 : 0 < γ0) (hl : 0 < l)
    {μ : Measure ℂ}
    (hμ : Measure.map (fun h : ℂ ↦ ‖h‖ ^ 2) μ = ProbabilityTheory.expMeasure 1) :
    Measure.map (receivedSnr γ0 l) μ = ProbabilityTheory.expMeasure (snrRate γ0 l) := by
  have hcomp : receivedSnr γ0 l = (fun x : ℝ ↦ γ0 * l * x) ∘ (fun h : ℂ ↦ ‖h‖ ^ 2) := by
    ext h
    exact receivedSnr_def γ0 l h
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hμ]
  exact map_snrScale_expMeasure_one hγ0 hl

/-- Under the canonical Rayleigh fading measure `rayleighChannelMeasure`, the instantaneous
received SNR `receivedSnr γ0 l` (`0 < γ0`, `0 < l`) follows `Exp(snrRate γ0 l)`. -/
theorem map_receivedSnr_rayleighChannelMeasure {γ0 l : ℝ} (hγ0 : 0 < γ0) (hl : 0 < l) :
    Measure.map (receivedSnr γ0 l) rayleighChannelMeasure =
      ProbabilityTheory.expMeasure (snrRate γ0 l) :=
  map_receivedSnr_of_normSq_eq_expMeasure_one hγ0 hl map_normSq_rayleighChannelMeasure

end ChannelAndParameters

section CRRSMA

/-- Complex baseband received signal at the base station for `CR-RSMA`, splitting the secondary
user's message into `xS1` (allocated fraction `α` of `pS`) and `xS2` (allocated fraction
`1 - α` of `pS`) alongside primary-user message `xP` and additive noise `n`. -/
@[nolint defsWithUnderscore]
def rsmaReceivedSignal (α lS pS : ℝ) (hS xS1 xS2 : ℂ) (lP pP : ℝ) (hP xP n : ℂ) : ℂ :=
  ↑(√(α * lS * pS)) * hS * xS1 + ↑(√((1 - α) * lS * pS)) * hS * xS2 +
    ↑(√(lP * pP)) * hP * xP + n

/-- Definitional unfolding lemma for `rsmaReceivedSignal`. -/
lemma rsmaReceivedSignal_def (α lS pS : ℝ) (hS xS1 xS2 : ℂ) (lP pP : ℝ) (hP xP n : ℂ) :
    rsmaReceivedSignal α lS pS hS xS1 xS2 lP pP hP xP n =
      ↑(√(α * lS * pS)) * hS * xS1 + ↑(√((1 - α) * lS * pS)) * hS * xS2 +
        ↑(√(lP * pP)) * hP * xP + n :=
  rsmaReceivedSignal.eq_1 α lS pS hS xS1 xS2 lP pP hP xP n

/-- Power allocation factor `α` for the CR-RSMA protocol. -/
@[nolint defsWithUnderscore]
def rsmaAlpha (θP γS γP : ℝ) : ℝ :=
  if γP / (γS + 1) ≥ θP then 0 else if γP < θP then 1 else 1 - (γP / θP - 1) / γS

/-- Definitional unfolding lemma for `rsmaAlpha`. -/
lemma rsmaAlpha_def (θP γS γP : ℝ) :
    rsmaAlpha θP γS γP =
      if γP / (γS + 1) ≥ θP then 0 else if γP < θP then 1 else 1 - (γP / θP - 1) / γS :=
  rsmaAlpha.eq_1 θP γS γP

/-- `rsmaAlpha` evaluates to `0` when `θP * (γS + 1) ≤ γP` and `0 ≤ γS`. -/
lemma rsmaAlpha_eq_zero_of_ge {θP γS γP : ℝ} (hγS : 0 ≤ γS) (hle : θP * (γS + 1) ≤ γP) :
    rsmaAlpha θP γS γP = 0 := by
  have hpos : 0 < γS + 1 := by linarith
  have hcond : γP / (γS + 1) ≥ θP := (le_div_iff₀ hpos).mpr hle
  simp only [rsmaAlpha_def, hcond, ↓reduceIte]

/-- `rsmaAlpha` evaluates to `1` when `0 ≤ γS`, `0 ≤ γP`, and `γP < θP`. -/
lemma rsmaAlpha_eq_one_of_lt {θP γS γP : ℝ} (hγS : 0 ≤ γS) (hγP : 0 ≤ γP) (hlt : γP < θP) :
    rsmaAlpha θP γS γP = 1 := by
  have hpos : 0 < γS + 1 := by linarith
  have hnot : ¬ (γP / (γS + 1) ≥ θP) := by
    rw [not_le, div_lt_iff₀ hpos]
    have hmul : θP ≤ θP * (γS + 1) := le_mul_of_one_le_right (hγP.trans hlt.le) (by linarith)
    linarith
  simp only [rsmaAlpha_def, hnot, hlt, ↓reduceIte]

/-- `rsmaAlpha` evaluates to `1 - (γP / θP - 1) / γS` in the intermediate regime
`θP ≤ γP < θP * (γS + 1)`. -/
lemma rsmaAlpha_eq_mid {θP γS γP : ℝ} (hγS : 0 ≤ γS)
    (hlo : θP ≤ γP) (hhi : γP < θP * (γS + 1)) :
    rsmaAlpha θP γS γP = 1 - (γP / θP - 1) / γS := by
  have hpos : 0 < γS + 1 := by linarith
  have hnot1 : ¬ (γP / (γS + 1) ≥ θP) := by
    rw [not_le, div_lt_iff₀ hpos]
    exact hhi
  have hnot2 : ¬ (γP < θP) := not_lt.mpr hlo
  simp only [rsmaAlpha_def, hnot1, hnot2, ↓reduceIte]

/-- In the intermediate regime `θP ≤ γP < θP * (γS + 1)`, `(1 - α) * γS = γP / θP - 1`. -/
lemma one_sub_rsmaAlpha_mul_eq {θP γS γP : ℝ} (hγS : 0 ≤ γS)
    (hlo : θP ≤ γP) (hhi : γP < θP * (γS + 1)) :
    (1 - rsmaAlpha θP γS γP) * γS = γP / θP - 1 := by
  have hγS_pos : 0 < γS := by
    by_contra hle
    have h0 : γS = 0 := le_antisymm (not_lt.mp hle) hγS
    subst h0
    linarith
  rw [rsmaAlpha_eq_mid hγS hlo hhi, sub_sub_cancel, div_mul_cancel₀ _ hγS_pos.ne']

/-- Feasibility bounds `0 ≤ rsmaAlpha ≤ 1` for all `0 < θP`, `0 ≤ γS`, `0 ≤ γP`. -/
lemma rsmaAlpha_mem_Icc {θP γS γP : ℝ} (hθP : 0 < θP) (hγS : 0 ≤ γS) (hγP : 0 ≤ γP) :
    rsmaAlpha θP γS γP ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h1 : θP * (γS + 1) ≤ γP
  · rw [rsmaAlpha_eq_zero_of_ge hγS h1]; exact ⟨le_rfl, zero_le_one⟩
  · push Not at h1
    by_cases h2 : γP < θP
    · rw [rsmaAlpha_eq_one_of_lt hγS hγP h2]; exact ⟨zero_le_one, le_rfl⟩
    · push Not at h2
      have hγS_pos : 0 < γS := by
        by_contra hle
        have h0 : γS = 0 := le_antisymm (not_lt.mp hle) hγS
        subst h0; linarith
      rw [rsmaAlpha_eq_mid hγS h2 h1]
      have hlo : 0 ≤ γP / θP - 1 := sub_nonneg.mpr ((one_le_div hθP).mpr h2)
      have hhi : γP / θP - 1 < γS := by
        have hlt : γP / θP < γS + 1 := (div_lt_iff₀' hθP).mpr h1
        linarith
      constructor
      · rw [sub_nonneg, div_le_one hγS_pos]; exact hhi.le
      · rw [sub_le_self_iff]; exact div_nonneg hlo hγS_pos.le

/-- Achievable PU rate in CR-RSMA (`B * log₂(1 + γP / ((1 - α) * γS + 1))`). -/
@[nolint defsWithUnderscore]
def puRateRSMA (B θP γS γP : ℝ) : ℝ :=
  B * Real.logb 2 (1 + γP / ((1 - rsmaAlpha θP γS γP) * γS + 1))

/-- Definitional unfolding lemma for `puRateRSMA`. -/
lemma puRateRSMA_def (B θP γS γP : ℝ) :
    puRateRSMA B θP γS γP =
      B * Real.logb 2 (1 + γP / ((1 - rsmaAlpha θP γS γP) * γS + 1)) :=
  puRateRSMA.eq_1 B θP γS γP

/-- **PU QoS guarantee for CR-RSMA**: whenever `γP ≥ θP`, the PU achieves at least the target
rate `B * log₂(1 + θP)` (and hence `R_{P,th}` when `θP = sinrThreshold B R_{P,th}`). -/
theorem puRateRSMA_ge_target {B θP γS γP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hγS : 0 ≤ γS) (hγP : θP ≤ γP) :
    B * Real.logb 2 (1 + θP) ≤ puRateRSMA B θP γS γP := by
  rw [puRateRSMA_def]
  refine mul_le_mul_of_nonneg_left ?_ hB.le
  refine Real.logb_le_logb_of_le (by norm_num) (by linarith) ?_
  rw [add_le_add_iff_left]
  by_cases h1 : θP * (γS + 1) ≤ γP
  · rw [rsmaAlpha_eq_zero_of_ge hγS h1, sub_zero, one_mul]
    exact (le_div_iff₀ (by linarith)).mpr h1
  · push Not at h1
    rw [one_sub_rsmaAlpha_mul_eq hγS hγP h1, sub_add_cancel]
    have hEq : γP / (γP / θP) = θP := by
      field_simp [(hθP.trans_le hγP).ne', hθP.ne']
    rw [hEq]

/-- **PU target-rate QoS guarantee for CR-RSMA**: whenever `sinrThreshold B Rth ≤ γP`, the PU
achieves at least its target rate `Rth`. -/
theorem puRateRSMA_ge_rth {B Rth γS γP : ℝ} (hB : 0 < B) (hR : 0 < Rth)
    (hγS : 0 ≤ γS) (hγP : sinrThreshold B Rth ≤ γP) :
    Rth ≤ puRateRSMA B (sinrThreshold B Rth) γS γP := by
  simpa [mul_logb_one_add_sinrThreshold hB.ne' Rth] using
    puRateRSMA_ge_target hB (sinrThreshold_pos hB hR) hγS hγP

/-- In the intermediate power-splitting regime `θP ≤ γP < θP * (γS + 1)` (`0 < α < 1`), the PU
in CR-RSMA achieves exact target rate `B * log₂(1 + θP)`. -/
theorem puRateRSMA_eq_target_of_mid {B θP γS γP : ℝ} (hθP : 0 < θP) (hγS : 0 ≤ γS)
    (hlo : θP ≤ γP) (hhi : γP < θP * (γS + 1)) :
    puRateRSMA B θP γS γP = B * Real.logb 2 (1 + θP) := by
  rw [puRateRSMA_def, one_sub_rsmaAlpha_mul_eq hγS hlo hhi, sub_add_cancel]
  have hEq : γP / (γP / θP) = θP := by
    field_simp [(hθP.trans_le hlo).ne', hθP.ne']
  rw [hEq]

/-- Exact three-regime piecewise characterization of `puRateRSMA`. -/
theorem puRateRSMA_eq_piecewise {B θP γS γP : ℝ} (hθP : 0 < θP) (hγS : 0 ≤ γS) (hγP : 0 ≤ γP) :
    puRateRSMA B θP γS γP =
      if γP < θP then B * Real.logb 2 (1 + γP)
      else if γP < θP * (1 + γS) then B * Real.logb 2 (1 + θP)
      else B * Real.logb 2 (1 + γP / (γS + 1)) := by
  by_cases hlt : γP < θP
  · simp only [hlt, ↓reduceIte]
    rw [puRateRSMA_def, rsmaAlpha_eq_one_of_lt hγS hγP hlt, sub_self, zero_mul, zero_add, div_one]
  · simp only [hlt, ↓reduceIte]
    have hge : θP ≤ γP := not_lt.mp hlt
    by_cases hmid : γP < θP * (1 + γS)
    · simp only [hmid, ↓reduceIte]
      exact puRateRSMA_eq_target_of_mid hθP hγS hge (by linarith)
    · simp only [hmid, ↓reduceIte]
      have hge2 : θP * (γS + 1) ≤ γP := by linarith [not_lt.mp hmid]
      rw [puRateRSMA_def, rsmaAlpha_eq_zero_of_ge hγS hge2, sub_zero, one_mul]

/-- Achievable SU rate in CR-RSMA. -/
@[nolint defsWithUnderscore]
def suRateRSMA (B θP γS γP : ℝ) : ℝ :=
  B * Real.logb 2 (1 + rsmaAlpha θP γS γP * γS /
    (γP + (1 - rsmaAlpha θP γS γP) * γS + 1)) +
  B * Real.logb 2 (1 + (1 - rsmaAlpha θP γS γP) * γS)

/-- Definitional unfolding lemma for `suRateRSMA`. -/
lemma suRateRSMA_def (B θP γS γP : ℝ) :
    suRateRSMA B θP γS γP =
      B * Real.logb 2 (1 + rsmaAlpha θP γS γP * γS /
        (γP + (1 - rsmaAlpha θP γS γP) * γS + 1)) +
      B * Real.logb 2 (1 + (1 - rsmaAlpha θP γS γP) * γS) :=
  suRateRSMA.eq_1 B θP γS γP

/-- Exact three-regime piecewise characterization of `suRateRSMA`. -/
theorem suRateRSMA_eq_piecewise {B θP γS γP : ℝ} (hθP : 0 < θP)
    (hγS : 0 ≤ γS) (hγP : 0 ≤ γP) :
    suRateRSMA B θP γS γP =
      if γP < θP then B * Real.logb 2 (1 + γS / (1 + γP))
      else if γP < θP * (1 + γS) then B * Real.logb 2 ((1 + γS + γP) / (1 + θP))
      else B * Real.logb 2 (1 + γS) := by
  rw [suRateRSMA_def]
  by_cases hlt : γP < θP
  · simp only [hlt, ↓reduceIte]
    rw [rsmaAlpha_eq_one_of_lt hγS hγP hlt, one_mul, sub_self, zero_mul, add_zero,
      add_zero, Real.logb_one, mul_zero, add_zero, add_comm γP 1]
  · simp only [hlt, ↓reduceIte]
    have hge : θP ≤ γP := not_lt.mp hlt
    by_cases hmid : γP < θP * (1 + γS)
    · simp only [hmid, ↓reduceIte]
      have hmid' : γP < θP * (γS + 1) := by linarith
      have h1m : (1 - rsmaAlpha θP γS γP) * γS = γP / θP - 1 :=
        one_sub_rsmaAlpha_mul_eq hγS hge hmid'
      have hα_mul : rsmaAlpha θP γS γP * γS = γS - (γP / θP - 1) := by linarith
      rw [h1m, hα_mul]
      have hden1 : 0 < γP + (γP / θP - 1) + 1 := by
        have : 1 ≤ γP / θP := (one_le_div hθP).mpr hge
        linarith [hθP.trans_le hge]
      have hden2 : 0 < γP / θP := div_pos (hθP.trans_le hge) hθP
      have harg1 : 1 + (γS - (γP / θP - 1)) / (γP + (γP / θP - 1) + 1) =
          (1 + γS + γP) / (γP / θP * (1 + θP)) := by
        field_simp [hden1.ne', hθP.ne', (hθP.trans_le hge).ne']
        ring
      have harg2 : 1 + (γP / θP - 1) = γP / θP := by ring
      have hpos1 : (1 + γS + γP) / (γP / θP * (1 + θP)) ≠ 0 := by positivity
      have hpos2 : γP / θP ≠ 0 := hden2.ne'
      rw [harg1, harg2, ← mul_add, ← Real.logb_mul hpos1 hpos2]
      congr 2
      field_simp [hden2.ne', (by positivity : 1 + θP ≠ 0)]
      exact div_self (hθP.trans_le hge).ne'
    · simp only [hmid, ↓reduceIte]
      have hge2 : θP * (γS + 1) ≤ γP := by linarith [not_lt.mp hmid]
      rw [rsmaAlpha_eq_zero_of_ge hγS hge2, zero_mul, zero_div, add_zero, Real.logb_one,
        mul_zero, zero_add, sub_zero, one_mul]

end CRRSMA

section CRSIC

/-- Complex baseband received signal at the base station for `CR-SIC`, where the secondary user
transmits a single message `xS` with power-control factor `c` alongside primary-user message
`xP` and additive noise `n`. -/
@[nolint defsWithUnderscore]
def sicReceivedSignal (c lS pS : ℝ) (hS xS : ℂ) (lP pP : ℝ) (hP xP n : ℂ) : ℂ :=
  ↑(√(lP * pP)) * hP * xP + ↑(√(c * lS * pS)) * hS * xS + n

/-- Definitional unfolding lemma for `sicReceivedSignal`. -/
lemma sicReceivedSignal_def (c lS pS : ℝ) (hS xS : ℂ) (lP pP : ℝ) (hP xP n : ℂ) :
    sicReceivedSignal c lS pS hS xS lP pP hP xP n =
      ↑(√(lP * pP)) * hP * xP + ↑(√(c * lS * pS)) * hS * xS + n :=
  sicReceivedSignal.eq_1 c lS pS hS xS lP pP hP xP n

/-- At `α = 0`, `rsmaReceivedSignal` reduces to `sicReceivedSignal` with `c = 1` on `xS2`. -/
lemma rsmaReceivedSignal_zero_eq_sicReceivedSignal_one
    (lS pS : ℝ) (hS xS1 xS : ℂ) (lP pP : ℝ) (hP xP n : ℂ) :
    rsmaReceivedSignal 0 lS pS hS xS1 xS lP pP hP xP n =
      sicReceivedSignal 1 lS pS hS xS lP pP hP xP n := by
  simp only [rsmaReceivedSignal_def, sicReceivedSignal_def, zero_mul, Real.sqrt_zero,
    Complex.ofReal_zero, sub_zero]
  ring

/-- At `α = 1`, `rsmaReceivedSignal` reduces to `sicReceivedSignal` with `c = 1` on `xS1`. -/
lemma rsmaReceivedSignal_one_eq_sicReceivedSignal_one
    (lS pS : ℝ) (hS xS xS2 : ℂ) (lP pP : ℝ) (hP xP n : ℂ) :
    rsmaReceivedSignal 1 lS pS hS xS xS2 lP pP hP xP n =
      sicReceivedSignal 1 lS pS hS xS lP pP hP xP n := by
  simp only [rsmaReceivedSignal_def, sicReceivedSignal_def, sub_self, zero_mul,
    Real.sqrt_zero, Complex.ofReal_zero]
  ring

/-- Binary decoding order at the BS for CR-SIC: either the SU is decoded first (`{SU, PU}`)
or the PU is decoded first (`{PU, SU}`). -/
inductive DecodingOrder
  | suFirst
  | puFirst

/-- `DecidableEq` instance for `DecodingOrder`. -/
@[nolint defsWithUnderscore]
instance instDecidableEqDecodingOrder : DecidableEq DecodingOrder
  | .suFirst, .suFirst => isTrue rfl
  | .puFirst, .puFirst => isTrue rfl
  | .suFirst, .puFirst => isFalse (by intro h; cases h)
  | .puFirst, .suFirst => isFalse (by intro h; cases h)

/-- `Repr` instance for `DecodingOrder`. -/
@[nolint defsWithUnderscore]
instance instReprDecodingOrder : Repr DecodingOrder where
  reprPrec
    | .suFirst, _ => "Papers.arxiv_2204_05825.DecodingOrder.suFirst"
    | .puFirst, _ => "Papers.arxiv_2204_05825.DecodingOrder.puFirst"

/-- Power allocation factor `c` for the CR-SIC protocol. -/
@[nolint defsWithUnderscore]
def sicPowerFactor (θP γS γP : ℝ) : ℝ :=
  if θP ≤ γP ∧ γP < θP * (γS + 1) then (γP / θP - 1) / γS else 1

/-- Definitional unfolding lemma for `sicPowerFactor`. -/
lemma sicPowerFactor_def (θP γS γP : ℝ) :
    sicPowerFactor θP γS γP =
      if θP ≤ γP ∧ γP < θP * (γS + 1) then (γP / θP - 1) / γS else 1 :=
  sicPowerFactor.eq_1 θP γS γP

/-- Feasibility bounds `0 ≤ sicPowerFactor ≤ 1` for `0 < θP`, `0 ≤ γS`. -/
lemma sicPowerFactor_mem_Icc {θP γS γP : ℝ} (hθP : 0 < θP) (hγS : 0 ≤ γS) :
    sicPowerFactor θP γS γP ∈ Set.Icc (0 : ℝ) 1 := by
  rw [sicPowerFactor_def]
  split_ifs with h
  · have hγS_pos : 0 < γS := by
      by_contra hle
      have h0 : γS = 0 := le_antisymm (not_lt.mp hle) hγS
      subst h0; linarith [h.1, h.2]
    have hlo : 0 ≤ γP / θP - 1 := sub_nonneg.mpr ((one_le_div hθP).mpr h.1)
    have hhi : γP / θP - 1 ≤ γS := by
      have hlt : γP / θP < γS + 1 := (div_lt_iff₀' hθP).mpr h.2
      linarith
    exact ⟨div_nonneg hlo hγS_pos.le, (div_le_one hγS_pos).mpr hhi⟩
  · exact ⟨zero_le_one, le_rfl⟩

/-- Exact characterization of strict power reduction `c < 1` in CR-SIC. -/
lemma sicPowerFactor_lt_one_iff {θP γS γP : ℝ} (hθP : 0 < θP) (hγS : 0 < γS) :
    sicPowerFactor θP γS γP < 1 ↔ θP ≤ γP ∧ γP < θP * (γS + 1) := by
  rw [sicPowerFactor_def]
  split_ifs with h
  · refine ⟨fun _ ↦ h, fun _ ↦ ?_⟩
    have hlt : γP / θP < γS + 1 := (div_lt_iff₀' hθP).mpr h.2
    exact (div_lt_one hγS).mpr (by linarith)
  · simp [h]

/-- Rate-maximizing CR-SIC decoding order `F`: decode SU first if PU is at or below threshold
`θP` or if decoding SU first yields higher SU SINR than decoding PU first with power factor `c`. -/
@[nolint defsWithUnderscore]
def sicDecodingOrder (θP γS γP : ℝ) : DecodingOrder :=
  if γP ≤ θP ∨ (θP < γP ∧ γS / (1 + γP) > γP / θP - 1) then .suFirst else .puFirst

/-- Definitional unfolding lemma for `sicDecodingOrder`. -/
lemma sicDecodingOrder_def (θP γS γP : ℝ) :
    sicDecodingOrder θP γS γP =
      if γP ≤ θP ∨ (θP < γP ∧ γS / (1 + γP) > γP / θP - 1) then .suFirst else .puFirst :=
  sicDecodingOrder.eq_1 θP γS γP

/-- Achievable SU rate in CR-SIC under an arbitrary decoding order `ord`. -/
@[nolint defsWithUnderscore]
def suRateSICWithOrder (B θP γS γP : ℝ) (ord : DecodingOrder) : ℝ :=
  match ord with
  | .suFirst => B * Real.logb 2 (1 + γS / (1 + γP))
  | .puFirst => B * Real.logb 2 (1 + sicPowerFactor θP γS γP * γS)

/-- Definitional unfolding lemma for `suRateSICWithOrder`. -/
lemma suRateSICWithOrder_def (B θP γS γP : ℝ) (ord : DecodingOrder) :
    suRateSICWithOrder B θP γS γP ord =
      match ord with
      | .suFirst => B * Real.logb 2 (1 + γS / (1 + γP))
      | .puFirst => B * Real.logb 2 (1 + sicPowerFactor θP γS γP * γS) := by
  unfold suRateSICWithOrder; rfl

/-- Achievable SU rate in CR-SIC under the rate-maximizing decoding order `sicDecodingOrder`. -/
@[nolint defsWithUnderscore]
def suRateSIC (B θP γS γP : ℝ) : ℝ :=
  suRateSICWithOrder B θP γS γP (sicDecodingOrder θP γS γP)

/-- Definitional unfolding lemma for `suRateSIC`. -/
lemma suRateSIC_def (B θP γS γP : ℝ) :
    suRateSIC B θP γS γP = suRateSICWithOrder B θP γS γP (sicDecodingOrder θP γS γP) :=
  suRateSIC.eq_1 B θP γS γP

/-- Achievable PU rate in CR-SIC under the decoding order `sicDecodingOrder`. -/
@[nolint defsWithUnderscore]
def puRateSIC (B θP γS γP : ℝ) : ℝ :=
  match sicDecodingOrder θP γS γP with
  | .suFirst => B * Real.logb 2 (1 + γP)
  | .puFirst => B * Real.logb 2 (1 + γP / (sicPowerFactor θP γS γP * γS + 1))

/-- Definitional unfolding lemma for `puRateSIC`. -/
lemma puRateSIC_def (B θP γS γP : ℝ) :
    puRateSIC B θP γS γP =
      match sicDecodingOrder θP γS γP with
      | .suFirst => B * Real.logb 2 (1 + γP)
      | .puFirst => B * Real.logb 2 (1 + γP / (sicPowerFactor θP γS γP * γS + 1)) := by
  unfold puRateSIC; rfl

/-- **PU QoS guarantee for CR-SIC**: whenever `γP ≥ θP`, the PU achieves at least the target
rate `B * log₂(1 + θP)`. -/
theorem puRateSIC_ge_target {B θP γS γP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hγS : 0 ≤ γS) (hγP : θP ≤ γP) :
    B * Real.logb 2 (1 + θP) ≤ puRateSIC B θP γS γP := by
  rw [puRateSIC_def]
  cases hord : sicDecodingOrder θP γS γP
  · dsimp only
    refine mul_le_mul_of_nonneg_left ?_ hB.le
    exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  · dsimp only
    refine mul_le_mul_of_nonneg_left ?_ hB.le
    refine Real.logb_le_logb_of_le (by norm_num) (by linarith) ?_
    rw [add_le_add_iff_left, sicPowerFactor_def]
    split_ifs with h
    · have hγS_pos : 0 < γS := by
        by_contra hle
        have h0 : γS = 0 := le_antisymm (not_lt.mp hle) hγS
        subst h0; linarith [h.1, h.2]
      rw [div_mul_cancel₀ _ hγS_pos.ne', sub_add_cancel]
      have hEq : γP / (γP / θP) = θP := by
        field_simp [(hθP.trans_le hγP).ne', hθP.ne']
      rw [hEq]
    · have hge : θP * (γS + 1) ≤ γP := by
        by_contra hlt
        exact h ⟨hγP, not_le.mp hlt⟩
      rw [one_mul, le_div_iff₀ (by linarith)]
      linarith

/-- **PU target-rate QoS guarantee for CR-SIC**: whenever `sinrThreshold B Rth ≤ γP`, the PU
achieves at least its target rate `Rth`. -/
theorem puRateSIC_ge_rth {B Rth γS γP : ℝ} (hB : 0 < B) (hR : 0 < Rth)
    (hγS : 0 ≤ γS) (hγP : sinrThreshold B Rth ≤ γP) :
    Rth ≤ puRateSIC B (sinrThreshold B Rth) γS γP := by
  simpa [mul_logb_one_add_sinrThreshold hB.ne' Rth] using
    puRateSIC_ge_target hB (sinrThreshold_pos hB hR) hγS hγP

/-- When `0 < γS` and `θP * (γS + 1) ≤ γP`, CR-SIC selects `{PU, SU}` (`puFirst`). -/
lemma sicDecodingOrder_eq_puFirst_of_ge {θP γS γP : ℝ} (hθP : 0 < θP)
    (hγS : 0 < γS) (hge : θP * (γS + 1) ≤ γP) :
    sicDecodingOrder θP γS γP = .puFirst := by
  have hgt : θP < γP := lt_of_lt_of_le (by nlinarith) hge
  have hnot1 : ¬ (γP ≤ θP) := not_le.mpr hgt
  have hnot2 : ¬ (θP < γP ∧ γS / (1 + γP) > γP / θP - 1) := by
    rintro ⟨_, hbad⟩
    have h1 : γS ≤ γP / θP - 1 := by
      have : γS + 1 ≤ γP / θP := (le_div_iff₀ hθP).mpr (by linarith)
      linarith
    have h2 : γS / (1 + γP) ≤ γS := div_le_self hγS.le (by linarith [hθP.trans hgt])
    linarith
  have hnot : ¬ (γP ≤ θP ∨ (θP < γP ∧ γS / (1 + γP) > γP / θP - 1)) :=
    not_or.mpr ⟨hnot1, hnot2⟩
  simp only [sicDecodingOrder_def, hnot, ↓reduceIte]

/-- **Optimality of the CR-SIC decoding order above `θP`**: for `θP < γP`, `sicDecodingOrder`
achieves the maximum SU rate over both decoding orders `{SU, PU}` and `{PU, SU}` subject to
PU QoS power control. -/
theorem suRateSIC_eq_max_of_gt {B θP γS γP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hγS : 0 ≤ γS) (hgt : θP < γP) :
    suRateSIC B θP γS γP =
      max (suRateSICWithOrder B θP γS γP .suFirst)
        (suRateSICWithOrder B θP γS γP .puFirst) := by
  have hc_mul : sicPowerFactor θP γS γP * γS = min (γP / θP - 1) γS := by
    rw [sicPowerFactor_def]
    split_ifs with h
    · have hγS_pos : 0 < γS := by
        by_contra hle
        have h0 : γS = 0 := le_antisymm (not_lt.mp hle) hγS
        subst h0; linarith [h.1, h.2]
      have hlt : γP / θP - 1 < γS := by
        have : γP / θP < γS + 1 := (div_lt_iff₀' hθP).mpr h.2
        linarith
      rw [div_mul_cancel₀ _ hγS_pos.ne', min_eq_left hlt.le]
    · have hge : θP * (γS + 1) ≤ γP := by
        by_contra hlt
        exact h ⟨hgt.le, not_le.mp hlt⟩
      have hle : γS ≤ γP / θP - 1 := by
        have : γS + 1 ≤ γP / θP := (le_div_iff₀ hθP).mpr (by linarith)
        linarith
      rw [one_mul, min_eq_right hle]
  have hnot1 : ¬ (γP ≤ θP) := not_le.mpr hgt
  have h1pos : 0 < 1 + γS / (1 + γP) := by
    have : 0 < 1 + γP := by linarith [hθP.trans hgt]
    positivity
  have h2pos : 0 < 1 + min (γP / θP - 1) γS := by
    have : 0 ≤ γP / θP - 1 := sub_nonneg.mpr ((one_le_div hθP).mpr hgt.le)
    positivity
  rw [suRateSIC_def, sicDecodingOrder_def]
  by_cases hcmp : γS / (1 + γP) > γP / θP - 1
  · have hcond : γP ≤ θP ∨ (θP < γP ∧ γS / (1 + γP) > γP / θP - 1) := Or.inr ⟨hgt, hcmp⟩
    simp only [hcond, ↓reduceIte]
    symm
    refine max_eq_left ?_
    rw [suRateSICWithOrder_def, suRateSICWithOrder_def, hc_mul]
    refine mul_le_mul_of_nonneg_left ?_ hB.le
    refine Real.logb_le_logb_of_le (by norm_num) h2pos ?_
    linarith [min_le_left (γP / θP - 1) γS]
  · have hcond : ¬ (γP ≤ θP ∨ (θP < γP ∧ γS / (1 + γP) > γP / θP - 1)) :=
      not_or.mpr ⟨hnot1, fun h ↦ hcmp h.2⟩
    simp only [hcond, ↓reduceIte]
    symm
    refine max_eq_right ?_
    rw [suRateSICWithOrder_def, suRateSICWithOrder_def, hc_mul]
    refine mul_le_mul_of_nonneg_left ?_ hB.le
    refine Real.logb_le_logb_of_le (by norm_num) h1pos ?_
    have hdiv : γS / (1 + γP) ≤ γS := div_le_self hγS (by linarith [hθP.trans hgt])
    linarith [le_min (not_lt.mp hcmp) hdiv]

/-- **Optimality of the CR-SIC decoding order for all `θP ≤ γP`**: whenever `θP ≤ γP`,
`sicDecodingOrder` achieves the maximum SU rate over `{SU, PU}` and `{PU, SU}` while preserving
the PU target-rate guarantee. -/
theorem suRateSIC_eq_max_of_ge {B θP γS γP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hγS : 0 ≤ γS) (hge : θP ≤ γP) :
    suRateSIC B θP γS γP =
      max (suRateSICWithOrder B θP γS γP .suFirst)
        (suRateSICWithOrder B θP γS γP .puFirst) := by
  rcases eq_or_lt_of_le hge with rfl | hgt
  · rw [suRateSIC_def, sicDecodingOrder_def]
    simp only [le_rfl, true_or, ↓reduceIte]
    symm
    refine max_eq_left ?_
    rw [suRateSICWithOrder_def, suRateSICWithOrder_def, sicPowerFactor_def]
    by_cases h0 : γS = 0
    · subst h0
      simp
    · have hγS_pos : 0 < γS := lt_of_le_of_ne hγS (Ne.symm h0)
      split_ifs with hcond
      · rw [div_self hθP.ne', sub_self, zero_div, zero_mul, add_zero, Real.logb_one, mul_zero]
        have hdiv : 0 ≤ γS / (1 + θP) := div_nonneg hγS (by linarith)
        exact mul_nonneg hB.le (Real.logb_nonneg (by norm_num) (by linarith))
      · exfalso
        exact hcond ⟨le_rfl, by nlinarith⟩
  · exact suRateSIC_eq_max_of_gt hB hθP hγS hgt

/-- Exact four-regime piecewise identity for `suRateSIC`. -/
theorem suRateSIC_eq_piecewise {B θP γS γP : ℝ} (hθP : 0 < θP) (hγS : 0 ≤ γS) :
    suRateSIC B θP γS γP =
      if γP ≤ θP then B * Real.logb 2 (1 + γS / (1 + γP))
      else if γP < θP * (1 + γS) then
        if γS / (1 + γP) > γP / θP - 1 then B * Real.logb 2 (1 + γS / (1 + γP))
        else B * Real.logb 2 (γP / θP)
      else B * Real.logb 2 (1 + γS) := by
  rw [suRateSIC_def, sicDecodingOrder_def]
  by_cases hle : γP ≤ θP
  · simp only [hle, true_or, ↓reduceIte, suRateSICWithOrder_def]
  · have hgt : θP < γP := not_le.mp hle
    simp only [hle, ↓reduceIte]
    by_cases hmid : γP < θP * (1 + γS)
    · simp only [hmid, ↓reduceIte]
      by_cases hcmp : γS / (1 + γP) > γP / θP - 1
      · simp only [hgt, hcmp, and_self, or_true, ↓reduceIte, suRateSICWithOrder_def]
      · simp only [hgt, hcmp, and_false, or_self, ↓reduceIte, suRateSICWithOrder_def,
          sicPowerFactor_def]
        split_ifs with h1
        · have hγS_pos : 0 < γS := by
            by_contra h0
            have heq : γS = 0 := le_antisymm (not_lt.mp h0) hγS
            subst heq; linarith
          rw [div_mul_cancel₀ _ hγS_pos.ne', add_sub_cancel]
        · exact absurd ⟨hgt.le, by linarith⟩ h1
    · simp only [hmid, ↓reduceIte]
      have hge : θP * (γS + 1) ≤ γP := by linarith [not_lt.mp hmid]
      have hnot : ¬ (γS / (1 + γP) > γP / θP - 1) := by
        intro hbad
        have h1 : γS ≤ γP / θP - 1 := by
          have : γS + 1 ≤ γP / θP := (le_div_iff₀ hθP).mpr (by linarith)
          linarith
        have h2 : γS / (1 + γP) ≤ γS := div_le_self hγS (by linarith)
        linarith
      have hnot2 : ¬ (θP ≤ γP ∧ γP < θP * (γS + 1)) := fun h ↦ (not_lt.mpr hge) h.2
      simp only [hgt, hnot, and_false, or_self, ↓reduceIte, suRateSICWithOrder_def,
        sicPowerFactor_def, hnot2, one_mul]

end CRSIC

section BaselinesAndPointwiseComparison

/-- Achievable SU rate under the conventional CSI-based NOMA baseline (`CSI`), where the SU is
always decoded first treating PU interference as noise. -/
@[nolint defsWithUnderscore]
def suRateCSI (B γS γP : ℝ) : ℝ :=
  B * Real.logb 2 (1 + γS / (1 + γP))

/-- Definitional unfolding lemma for `suRateCSI`. -/
lemma suRateCSI_def (B γS γP : ℝ) :
    suRateCSI B γS γP = B * Real.logb 2 (1 + γS / (1 + γP)) :=
  suRateCSI.eq_1 B γS γP

/-- Achievable SU rate under the conventional QoS-based NOMA baseline (`QoS`), where the PU is
decoded first and the SU achieves `B * log₂(1 + γS)` when `γP > θP * (γS + 1)` and `0`
otherwise. -/
@[nolint defsWithUnderscore]
def suRateQoS (B θP γS γP : ℝ) : ℝ :=
  if θP * (γS + 1) < γP then B * Real.logb 2 (1 + γS) else 0

/-- Definitional unfolding lemma for `suRateQoS`. -/
lemma suRateQoS_def (B θP γS γP : ℝ) :
    suRateQoS B θP γS γP = if θP * (γS + 1) < γP then B * Real.logb 2 (1 + γS) else 0 :=
  suRateQoS.eq_1 B θP γS γP

/-- Pointwise dominance of CR-SIC over the `CSI` baseline (`0 < B`, `0 < θP`, `0 ≤ γS`). -/
theorem suRateCSI_le_suRateSIC {B θP γS γP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hγS : 0 ≤ γS) :
    suRateCSI B γS γP ≤ suRateSIC B θP γS γP := by
  rw [suRateCSI_def]
  by_cases hle : γP ≤ θP
  · simp only [suRateSIC_def, sicDecodingOrder_def, hle, true_or, ↓reduceIte,
      suRateSICWithOrder_def, le_refl]
  · have hgt : θP < γP := not_le.mp hle
    rw [suRateSIC_eq_max_of_gt hB hθP hγS hgt]
    exact le_max_left _ _

/-- Strict pointwise dominance of CR-SIC over the `CSI` baseline on the QoS-feasible regime
`θP * (1 + γS) ≤ γP` when `0 < B`, `0 < θP`, `0 < γS`, and `0 < γP`. -/
theorem suRateCSI_lt_suRateSIC_of_ge {B θP γS γP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hγS : 0 < γS) (hγP : 0 < γP) (hge : θP * (1 + γS) ≤ γP) :
    suRateCSI B γS γP < suRateSIC B θP γS γP := by
  have hge' : θP * (γS + 1) ≤ γP := by linarith
  have hnot : ¬ (θP ≤ γP ∧ γP < θP * (γS + 1)) := fun h ↦ hge'.not_gt h.2
  rw [suRateCSI_def, suRateSIC_def, sicDecodingOrder_eq_puFirst_of_ge hθP hγS hge',
    suRateSICWithOrder_def, sicPowerFactor_def, (ite_eq_right_iff.mpr fun h ↦ absurd h hnot),
    one_mul]
  refine mul_lt_mul_of_pos_left (Real.logb_lt_logb (by norm_num) ?_ ?_) hB
  · have : 0 < 1 + γP := by linarith
    positivity
  · linarith [div_lt_self hγS (by linarith : 1 < 1 + γP)]

/-- Pointwise dominance of CR-SIC over the `QoS` baseline (`0 < B`, `0 < θP`, `0 ≤ γS`,
`0 ≤ γP`). -/
theorem suRateQoS_le_suRateSIC {B θP γS γP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hγS : 0 ≤ γS) (hγP : 0 ≤ γP) :
    suRateQoS B θP γS γP ≤ suRateSIC B θP γS γP := by
  rw [suRateQoS_def, suRateSIC_eq_piecewise hθP hγS]
  by_cases hq : θP * (γS + 1) < γP
  · have hnot1 : ¬ γP ≤ θP := not_le.mpr (lt_of_le_of_lt (by nlinarith) hq)
    have hnot2 : ¬ γP < θP * (1 + γS) := not_lt.mpr (by linarith)
    simp only [hq, hnot1, hnot2, ↓reduceIte, le_refl]
  · simp only [hq, ↓reduceIte]
    by_cases hle : γP ≤ θP
    · simp only [hle, ↓reduceIte]
      exact mul_nonneg hB.le (Real.logb_nonneg (by norm_num)
        (by linarith [div_nonneg hγS (by linarith : 0 ≤ 1 + γP)]))
    · simp only [hle, ↓reduceIte]
      by_cases hmid : γP < θP * (1 + γS)
      · simp only [hmid, ↓reduceIte]
        by_cases hcmp : γS / (1 + γP) > γP / θP - 1
        · simp only [hcmp, ↓reduceIte]
          exact mul_nonneg hB.le (Real.logb_nonneg (by norm_num)
            (by linarith [div_nonneg hγS (by linarith : 0 ≤ 1 + γP)]))
        · simp only [hcmp, ↓reduceIte]
          have h1 : 1 ≤ γP / θP := (one_le_div hθP).mpr (not_le.mp hle).le
          exact mul_nonneg hB.le (Real.logb_nonneg (by norm_num) h1)
      · simp only [hmid, ↓reduceIte]
        exact mul_nonneg hB.le (Real.logb_nonneg (by norm_num) (by linarith))

/-- Pointwise non-strict dominance of CR-RSMA over CR-SIC (`suRateSIC ≤ suRateRSMA`). -/
theorem suRateSIC_le_suRateRSMA {B θP γS γP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hγS : 0 ≤ γS) (hγP : 0 ≤ γP) :
    suRateSIC B θP γS γP ≤ suRateRSMA B θP γS γP := by
  rw [suRateSIC_eq_piecewise hθP hγS, suRateRSMA_eq_piecewise hθP hγS hγP]
  by_cases hlt : γP < θP
  · simp only [hlt, hlt.le, ↓reduceIte, le_refl]
  · by_cases heq : γP = θP
    · subst heq
      by_cases hγS0 : γS = 0
      · subst hγS0
        simp only [le_rfl, lt_irrefl, ↓reduceIte, mul_one, zero_div, add_zero, Real.logb_one,
          mul_zero]
      · have hγS_pos : 0 < γS := lt_of_le_of_ne hγS (Ne.symm hγS0)
        have hmid : γP < γP * (1 + γS) := by nlinarith
        simp only [le_rfl, lt_irrefl, hmid, ↓reduceIte]
        have harg : (1 + γS + γP) / (1 + γP) = 1 + γS / (1 + γP) := by
          field_simp [(by positivity : 1 + γP ≠ 0)]; ring
        rw [harg]
    · have hgt : θP < γP := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      have hnot_le : ¬ γP ≤ θP := not_le.mpr hgt
      simp only [hnot_le, hlt, ↓reduceIte]
      by_cases hmid : γP < θP * (1 + γS)
      · simp only [hmid, ↓reduceIte]
        have h1pos : 0 < 1 + γS / (1 + γP) := by positivity
        have h2pos : 0 < γP / θP := div_pos (hθP.trans hgt) hθP
        split_ifs
        · refine mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num) h1pos ?_) hB.le
          have hsub : 1 + γS / (1 + γP) = (1 + γS + γP) / (1 + γP) := by
            field_simp [(by positivity : 1 + γP ≠ 0)]; ring
          rw [hsub]
          exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
        · refine mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num) h2pos ?_) hB.le
          rw [div_le_div_iff₀ hθP (by linarith)]
          nlinarith
      · simp only [hmid, ↓reduceIte, le_rfl]

/-- Exact pointwise strict superiority characterization: `suRateSIC < suRateRSMA` if and only if
`θP < γP < θP * (1 + γS)` (equivalently `0 < c < 1` with `0 < γS`). At the left endpoint
`γP = θP` and on `[θP * (1 + γS), ∞)`, both schemes achieve identical instantaneous SU rate. -/
theorem suRateSIC_lt_suRateRSMA_iff {B θP γS γP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hγS : 0 ≤ γS) (hγP : 0 ≤ γP) :
    suRateSIC B θP γS γP < suRateRSMA B θP γS γP ↔ θP < γP ∧ γP < θP * (1 + γS) := by
  rw [suRateSIC_eq_piecewise hθP hγS, suRateRSMA_eq_piecewise hθP hγS hγP]
  by_cases hlt : γP < θP
  · simp only [hlt, hlt.le, ↓reduceIte, lt_irrefl]
    exact ⟨False.elim, fun h ↦ hlt.not_gt h.1⟩
  · by_cases heq : γP = θP
    · subst heq
      by_cases hγS0 : γS = 0
      · subst hγS0
        simp only [le_rfl, lt_irrefl, ↓reduceIte, mul_one, zero_div, add_zero, Real.logb_one,
          mul_zero]
        simp
      · have hγS_pos : 0 < γS := lt_of_le_of_ne hγS (Ne.symm hγS0)
        have hmid : γP < γP * (1 + γS) := by nlinarith
        simp only [le_rfl, lt_irrefl, hmid, ↓reduceIte]
        have harg : (1 + γS + γP) / (1 + γP) = 1 + γS / (1 + γP) := by
          field_simp [(by positivity : 1 + γP ≠ 0)]; ring
        rw [harg]
        simp
    · have hgt : θP < γP := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      have hnot_le : ¬ γP ≤ θP := not_le.mpr hgt
      simp only [hnot_le, hlt, ↓reduceIte]
      by_cases hmid : γP < θP * (1 + γS)
      · simp only [hmid, ↓reduceIte, hgt, and_self, iff_true]
        have h1pos : 0 < 1 + γS / (1 + γP) := by positivity
        have h2pos : 0 < γP / θP := div_pos (hθP.trans hgt) hθP
        split_ifs
        · refine mul_lt_mul_of_pos_left (Real.logb_lt_logb (by norm_num) h1pos ?_) hB
          have hsub : 1 + γS / (1 + γP) = (1 + γS + γP) / (1 + γP) := by
            field_simp [(by positivity : 1 + γP ≠ 0)]; ring
          rw [hsub]
          exact div_lt_div_of_pos_left (by positivity) (by linarith) (by linarith)
        · refine mul_lt_mul_of_pos_left (Real.logb_lt_logb (by norm_num) h2pos ?_) hB
          rw [div_lt_div_iff₀ hθP (by linarith)]
          nlinarith
      · simp only [hmid, ↓reduceIte, lt_irrefl]
        simp

/-- Outside the open intermediate interval `(θP, θP * (1 + γS))`, CR-RSMA and CR-SIC yield the
exact same instantaneous SU rate. -/
lemma suRateRSMA_eq_suRateSIC_of_not_mem_Ioo {B θP γS γP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hγS : 0 ≤ γS) (hγP : 0 ≤ γP) (hnot : ¬ (θP < γP ∧ γP < θP * (1 + γS))) :
    suRateRSMA B θP γS γP = suRateSIC B θP γS γP :=
  le_antisymm (not_lt.mp ((suRateSIC_lt_suRateRSMA_iff hB hθP hγS hγP).not.mpr hnot))
    (suRateSIC_le_suRateRSMA hB hθP hγS hγP)

end BaselinesAndPointwiseComparison

end Papers.arxiv_2204_05825

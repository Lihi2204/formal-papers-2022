module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shima Salar Hosseini, Paeiz Azmi, Nader
   Mokari, "Average Age of Information Minimization in Reliable Covert Communication on
   Time-Varying Channels", arXiv:2205.01533 (v1), https://arxiv.org/abs/2205.01533. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import PaperLib.InformationTheory.ChannelCapacity.NomaChannel

/-!
# Definitions for Reliable Covert PD-NOMA Communication with Minimum AoI

This module defines the wireless channel model, power-domain non-orthogonal multiple access
(PD-NOMA) achievable rates, Willie's log-uniform noise uncertainty radiometer model, age of
information (AoI) and age of channel variation (AoC) metrics, the joint non-convex optimization
problem, and the alternating linear-programming and successive convex approximation (SCA)
subproblems from `arXiv:2205.01533v1`.

## Main declarations

- **Channel and PD-NOMA rates**: `pathLossChannelGain`, `nomaInterferencePower`,
  `nomaAchievableRateNat`, `nomaAchievableRateBits`, `totalTransmitPower`.
- **Log-uniform noise uncertainty and radiometer detection**: `noiseUncertaintyPdf`,
  `noiseUncertaintyMeasure`, `willieFalseAlarmProb`, `willieMissDetectionProb`,
  `willieTotalErrorRate`, `willieFalseAlarmClosedForm`, `willieMissDetectionClosedForm`,
  `willieTotalErrorClosedForm`, `optimalDetectionThreshold`, `minTotalErrorRatePaperFormula`.
- **AoI, AoC coherence constraint, and optimization problems**: `instantaneousAoI`, `averageAoI`,
  `slottedPacketCount`, `IsJointFeasible`, `IsAoISubproblemFeasible`, `IsPowerSubproblemFeasible`,
  `scaRateLowerBound`, `IsScaSubproblemFeasible`.

## Source correspondence

Corresponds to `2022-05-03.tex` (`arXiv:2205.01533v1`):
- Section II.A: path-loss fading gain and PD-NOMA achievable rate.
- Section II.B–C: log-uniform noise uncertainty and detection error probabilities.
- Section II.D–E: instantaneous and
  average AoI, AoC coherence bound, and slotted packet splitting.
- Section III: joint optimization problem, AoI LP subproblem, power control subproblem, and
  SCA convex inner approximation.
- Appendix A: piecewise total detection error rate.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2205_01533/Errata.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2205_01533

open MeasureTheory

/-! ### 1. Channel Model and PD-NOMA Achievable Rates -/

/-- Path-loss and small-scale fading channel gain `h_{am} = χ_{am} d_{am}^{-α}`. -/
noncomputable def pathLossChannelGain (χ d α : ℝ) : ℝ :=
  χ * d ^ (-α)

/-- Unfolding lemma for `pathLossChannelGain`. -/
theorem pathLossChannelGain_def (χ d α : ℝ) :
    pathLossChannelGain χ d α = χ * d ^ (-α) :=
  rfl

/-- Multi-user interference power `∑_{j = k+1}^K p_j` experienced by user `k` after SIC. -/
def nomaInterferencePower {K : ℕ} (p : Fin K → ℝ) (k : Fin K) : ℝ :=
  ∑ j : Fin K with k < j, p j

/-- Unfolding lemma for `nomaInterferencePower`. -/
theorem nomaInterferencePower_def {K : ℕ} (p : Fin K → ℝ) (k : Fin K) :
    nomaInterferencePower p k = ∑ j : Fin K with k < j, p j :=
  rfl

/-- Zero-power simplification for `nomaInterferencePower`. -/
@[simp]
theorem nomaInterferencePower_zero {K : ℕ} (k : Fin K) :
    nomaInterferencePower (0 : Fin K → ℝ) k = 0 := by
  simp [nomaInterferencePower]

/-- Achievable PD-NOMA data rate `R_k = ln(1 + h_{ak} p_k / (h_{ak} ∑_{j > k} p_j + σ²))` in nats
per channel use. -/
noncomputable def nomaAchievableRateNat {K : ℕ} (h p : Fin K → ℝ) (σSq : ℝ) (k : Fin K) : ℝ :=
  Real.log (1 + h k * p k / (h k * nomaInterferencePower p k + σSq))

/-- Unfolding lemma for `nomaAchievableRateNat`. -/
theorem nomaAchievableRateNat_def {K : ℕ} (h p : Fin K → ℝ) (σSq : ℝ) (k : Fin K) :
    nomaAchievableRateNat h p σSq k =
      Real.log (1 + h k * p k / (h k * nomaInterferencePower p k + σSq)) :=
  rfl

/-- Achievable PD-NOMA data rate `log₂(1 + h_{ak} p_k / (h_{ak} ∑_{j > k} p_j + σ²))` in bits per
second per Hz. -/
noncomputable def nomaAchievableRateBits {K : ℕ} (h p : Fin K → ℝ) (σSq : ℝ) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + h k * p k / (h k * nomaInterferencePower p k + σSq))

/-- Unfolding lemma for `nomaAchievableRateBits`. -/
theorem nomaAchievableRateBits_def {K : ℕ} (h p : Fin K → ℝ) (σSq : ℝ) (k : Fin K) :
    nomaAchievableRateBits h p σSq k =
      Real.logb 2 (1 + h k * p k / (h k * nomaInterferencePower p k + σSq)) :=
  rfl

/-- Total transmit power `p_a = ∑_{k=1}^K p_k` radiated by Alice. -/
def totalTransmitPower {K : ℕ} (p : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, p k

/-- Unfolding lemma for `totalTransmitPower`. -/
theorem totalTransmitPower_def {K : ℕ} (p : Fin K → ℝ) :
    totalTransmitPower p = ∑ k : Fin K, p k :=
  rfl

/-- Zero-vector simplification for `totalTransmitPower`. -/
@[simp]
theorem totalTransmitPower_zero (K : ℕ) :
    totalTransmitPower (0 : Fin K → ℝ) = 0 := by
  simp [totalTransmitPower]

/-! ### 2. Log-Uniform Noise Uncertainty and Radiometer Detection at Willie -/

/-- Probability density function `f_{σ_w²}(x)` of Willie's log-uniform noise variance supported on
`[σ̌² / μ, μ σ̌²]`, given by `1 / (2 ln(μ) x)` inside the support and `0` outside. -/
noncomputable def noiseUncertaintyPdf (σSq₀ μ x : ℝ) : ℝ :=
  if σSq₀ / μ ≤ x ∧ x ≤ μ * σSq₀ then 1 / (2 * Real.log μ * x) else 0

/-- Unfolding lemma for `noiseUncertaintyPdf`. -/
theorem noiseUncertaintyPdf_def (σSq₀ μ x : ℝ) :
    noiseUncertaintyPdf σSq₀ μ x =
      if σSq₀ / μ ≤ x ∧ x ≤ μ * σSq₀ then 1 / (2 * Real.log μ * x) else 0 :=
  rfl

/-- Probability measure of Willie's noise variance `σ_w²` induced by `noiseUncertaintyPdf` with
respect to Lebesgue measure on `ℝ`. -/
noncomputable def noiseUncertaintyMeasure (σSq₀ μ : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (noiseUncertaintyPdf σSq₀ μ x))

/-- Unfolding lemma for `noiseUncertaintyMeasure`. -/
theorem noiseUncertaintyMeasure_def (σSq₀ μ : ℝ) :
    noiseUncertaintyMeasure σSq₀ μ =
      volume.withDensity (fun x ↦ ENNReal.ofReal (noiseUncertaintyPdf σSq₀ μ x)) :=
  rfl

/-- False alarm probability `P_{FA}(ϑ) = Pr{σ_w² ≥ ϑ}` at Willie's radiometer for detection
threshold `ϑ`. -/
noncomputable def willieFalseAlarmProb (σSq₀ μ ϑ : ℝ) : ℝ :=
  (noiseUncertaintyMeasure σSq₀ μ).real (Set.Ici ϑ)

/-- Unfolding lemma for `willieFalseAlarmProb`. -/
theorem willieFalseAlarmProb_def (σSq₀ μ ϑ : ℝ) :
    willieFalseAlarmProb σSq₀ μ ϑ = (noiseUncertaintyMeasure σSq₀ μ).real (Set.Ici ϑ) :=
  rfl

/-- Miss detection probability `P_{MD}(ϑ) = Pr{p_a h_{aw} + σ_w² ≤ ϑ}` at Willie's radiometer for
transmit power `p_a`, warden channel gain `h_{aw}`, and detection threshold `ϑ`. -/
noncomputable def willieMissDetectionProb (σSq₀ μ pₐ hₐw ϑ : ℝ) : ℝ :=
  (noiseUncertaintyMeasure σSq₀ μ).real (Set.Iic (ϑ - pₐ * hₐw))

/-- Unfolding lemma for `willieMissDetectionProb`. -/
theorem willieMissDetectionProb_def (σSq₀ μ pₐ hₐw ϑ : ℝ) :
    willieMissDetectionProb σSq₀ μ pₐ hₐw ϑ =
      (noiseUncertaintyMeasure σSq₀ μ).real (Set.Iic (ϑ - pₐ * hₐw)) :=
  rfl

/-- Total detection error rate `ξ(ϑ) = P_{FA}(ϑ) + P_{MD}(ϑ)` at Willie's radiometer. -/
noncomputable def willieTotalErrorRate (σSq₀ μ pₐ hₐw ϑ : ℝ) : ℝ :=
  willieFalseAlarmProb σSq₀ μ ϑ + willieMissDetectionProb σSq₀ μ pₐ hₐw ϑ

/-- Unfolding lemma for `willieTotalErrorRate`. -/
theorem willieTotalErrorRate_def (σSq₀ μ pₐ hₐw ϑ : ℝ) :
    willieTotalErrorRate σSq₀ μ pₐ hₐw ϑ =
      willieFalseAlarmProb σSq₀ μ ϑ + willieMissDetectionProb σSq₀ μ pₐ hₐw ϑ :=
  rfl

/-- Closed-form piecewise formula for Willie's false alarm probability `P_{FA}(ϑ)`. -/
noncomputable def willieFalseAlarmClosedForm (σSq₀ μ ϑ : ℝ) : ℝ :=
  if ϑ < σSq₀ / μ then 1
  else if ϑ ≤ σSq₀ * μ then (1 / (2 * Real.log μ)) * Real.log (σSq₀ * μ / ϑ)
  else 0

/-- Unfolding lemma for `willieFalseAlarmClosedForm`. -/
theorem willieFalseAlarmClosedForm_def (σSq₀ μ ϑ : ℝ) :
    willieFalseAlarmClosedForm σSq₀ μ ϑ =
      if ϑ < σSq₀ / μ then 1
      else if ϑ ≤ σSq₀ * μ then (1 / (2 * Real.log μ)) * Real.log (σSq₀ * μ / ϑ)
      else 0 :=
  rfl

/-- Closed-form piecewise formula for Willie's miss detection probability `P_{MD}(ϑ)`. -/
noncomputable def willieMissDetectionClosedForm (σSq₀ μ pₐ hₐw ϑ : ℝ) : ℝ :=
  if ϑ < pₐ * hₐw + σSq₀ / μ then 0
  else if ϑ ≤ pₐ * hₐw + σSq₀ * μ then
    (1 / (2 * Real.log μ)) * Real.log (μ * (ϑ - pₐ * hₐw) / σSq₀)
  else 1

/-- Unfolding lemma for `willieMissDetectionClosedForm`. -/
theorem willieMissDetectionClosedForm_def (σSq₀ μ pₐ hₐw ϑ : ℝ) :
    willieMissDetectionClosedForm σSq₀ μ pₐ hₐw ϑ =
      if ϑ < pₐ * hₐw + σSq₀ / μ then 0
      else if ϑ ≤ pₐ * hₐw + σSq₀ * μ then
        (1 / (2 * Real.log μ)) * Real.log (μ * (ϑ - pₐ * hₐw) / σSq₀)
      else 1 :=
  rfl

/-- Closed-form piecewise formula for Willie's total detection error rate `ξ(ϑ)`. -/
noncomputable def willieTotalErrorClosedForm (σSq₀ μ pₐ hₐw ϑ : ℝ) : ℝ :=
  willieFalseAlarmClosedForm σSq₀ μ ϑ + willieMissDetectionClosedForm σSq₀ μ pₐ hₐw ϑ

/-- Unfolding lemma for `willieTotalErrorClosedForm`. -/
theorem willieTotalErrorClosedForm_def (σSq₀ μ pₐ hₐw ϑ : ℝ) :
    willieTotalErrorClosedForm σSq₀ μ pₐ hₐw ϑ =
      willieFalseAlarmClosedForm σSq₀ μ ϑ + willieMissDetectionClosedForm σSq₀ μ pₐ hₐw ϑ :=
  rfl

/-- Willie's optimal radiometer detection threshold `ϑ* = p_a h_{aw} + σ̌² / μ`. -/
noncomputable def optimalDetectionThreshold (σSq₀ μ pₐ hₐw : ℝ) : ℝ :=
  pₐ * hₐw + σSq₀ / μ

/-- Unfolding lemma for `optimalDetectionThreshold`. -/
theorem optimalDetectionThreshold_def (σSq₀ μ pₐ hₐw : ℝ) :
    optimalDetectionThreshold σSq₀ μ pₐ hₐw = pₐ * hₐw + σSq₀ / μ :=
  rfl

/-- Closed-form minimum total error rate expression
`ξ* = (1 / (2 ln μ)) ln(μ σ̌² / (p_a h_{aw} + σ̌² / μ))` from Theorem 1 of the paper. -/
noncomputable def minTotalErrorRatePaperFormula (σSq₀ μ pₐ hₐw : ℝ) : ℝ :=
  (1 / (2 * Real.log μ)) * Real.log (μ * σSq₀ / (pₐ * hₐw + σSq₀ / μ))

/-- Unfolding lemma for `minTotalErrorRatePaperFormula`. -/
theorem minTotalErrorRatePaperFormula_def (σSq₀ μ pₐ hₐw : ℝ) :
    minTotalErrorRatePaperFormula σSq₀ μ pₐ hₐw =
      (1 / (2 * Real.log μ)) * Real.log (μ * σSq₀ / (pₐ * hₐw + σSq₀ / μ)) :=
  rfl

/-! ### 3. Age of Information, AoC Coherence Constraint, and Optimization Problems -/

/-- Instantaneous age of information `d_k(t) = t - a_k(t)` at time `t` for generation time
`a_k(t)`. -/
def instantaneousAoI (t a : ℝ) : ℝ :=
  t - a

/-- Unfolding lemma for `instantaneousAoI`. -/
theorem instantaneousAoI_def (t a : ℝ) :
    instantaneousAoI t a = t - a :=
  rfl

/-- Average age of information `Ā_a = (1 / K) ∑_{k=1}^K d_k` across `K` users. -/
noncomputable def averageAoI {K : ℕ} (d : Fin K → ℝ) : ℝ :=
  (∑ k : Fin K, d k) / (K : ℝ)

/-- Unfolding lemma for `averageAoI`. -/
theorem averageAoI_def {K : ℕ} (d : Fin K → ℝ) :
    averageAoI d = (∑ k : Fin K, d k) / (K : ℝ) :=
  rfl

/-- Zero-delay simplification for `averageAoI`. -/
@[simp]
theorem averageAoI_zero (K : ℕ) :
    averageAoI (0 : Fin K → ℝ) = 0 := by
  simp [averageAoI]

/-- Constant-delay simplification for `averageAoI`. -/
@[simp]
theorem averageAoI_const {K : ℕ} (hK : 0 < K) (c : ℝ) :
    averageAoI (fun _ : Fin K ↦ c) = c := by
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  simp [averageAoI, hK']

/-- Number of coherence slots `n = d_k / τ` required when packet service duration `d_k` is split
across coherence intervals of duration `τ`. -/
noncomputable def slottedPacketCount (d τ : ℝ) : ℝ :=
  d / τ

/-- Unfolding lemma for `slottedPacketCount`. -/
theorem slottedPacketCount_def (d τ : ℝ) :
    slottedPacketCount d τ = d / τ :=
  rfl

/-- Joint feasibility predicate for the main reliable covert PD-NOMA AoI minimization problem
(constraints (11b)–(11e) together with nonnegativity of powers and delays). -/
def IsJointFeasible {K : ℕ} (h : Fin K → ℝ)
    (hₐw σSq σSq₀ μ τ δ Pmax εw S B : ℝ) (p d : Fin K → ℝ) : Prop :=
  (∀ k : Fin K, 0 ≤ p k) ∧
  (∀ k : Fin K, 0 < d k) ∧
  (∀ k : Fin K, d k ≤ τ - δ) ∧
  totalTransmitPower p ≤ Pmax ∧
  1 - εw ≤ minTotalErrorRatePaperFormula σSq₀ μ (totalTransmitPower p) hₐw ∧
  (∀ k : Fin K, S / B ≤ d k * nomaAchievableRateBits h p σSq k)

/-- Unfolding characterization of `IsJointFeasible`. -/
@[simp]
theorem isJointFeasible_iff {K : ℕ} (h : Fin K → ℝ)
    (hₐw σSq σSq₀ μ τ δ Pmax εw S B : ℝ) (p d : Fin K → ℝ) :
    IsJointFeasible h hₐw σSq σSq₀ μ τ δ Pmax εw S B p d ↔
      (∀ k : Fin K, 0 ≤ p k) ∧
      (∀ k : Fin K, 0 < d k) ∧
      (∀ k : Fin K, d k ≤ τ - δ) ∧
      totalTransmitPower p ≤ Pmax ∧
      1 - εw ≤ minTotalErrorRatePaperFormula σSq₀ μ (totalTransmitPower p) hₐw ∧
      (∀ k : Fin K, S / B ≤ d k * nomaAchievableRateBits h p σSq k) :=
  Iff.rfl

/-- Feasibility predicate for the AoI linear programming subproblem (12) for fixed power vector
`p`. -/
def IsAoISubproblemFeasible {K : ℕ} (h : Fin K → ℝ)
    (σSq τ δ S B : ℝ) (p d : Fin K → ℝ) : Prop :=
  (∀ k : Fin K, 0 < d k) ∧
  (∀ k : Fin K, d k ≤ τ - δ) ∧
  (∀ k : Fin K, S / B ≤ d k * nomaAchievableRateBits h p σSq k)

/-- Unfolding characterization of `IsAoISubproblemFeasible`. -/
@[simp]
theorem isAoISubproblemFeasible_iff {K : ℕ} (h : Fin K → ℝ)
    (σSq τ δ S B : ℝ) (p d : Fin K → ℝ) :
    IsAoISubproblemFeasible h σSq τ δ S B p d ↔
      (∀ k : Fin K, 0 < d k) ∧
      (∀ k : Fin K, d k ≤ τ - δ) ∧
      (∀ k : Fin K, S / B ≤ d k * nomaAchievableRateBits h p σSq k) :=
  Iff.rfl

/-- Feasibility predicate for the power allocation subproblem (13) for fixed AoI vector `d`. -/
def IsPowerSubproblemFeasible {K : ℕ} (h : Fin K → ℝ)
    (hₐw σSq σSq₀ μ Pmax εw S B : ℝ) (p d : Fin K → ℝ) : Prop :=
  (∀ k : Fin K, 0 ≤ p k) ∧
  totalTransmitPower p ≤ Pmax ∧
  1 - εw ≤ minTotalErrorRatePaperFormula σSq₀ μ (totalTransmitPower p) hₐw ∧
  (∀ k : Fin K, S / B ≤ d k * nomaAchievableRateBits h p σSq k)

/-- Unfolding characterization of `IsPowerSubproblemFeasible`. -/
@[simp]
theorem isPowerSubproblemFeasible_iff {K : ℕ} (h : Fin K → ℝ)
    (hₐw σSq σSq₀ μ Pmax εw S B : ℝ) (p d : Fin K → ℝ) :
    IsPowerSubproblemFeasible h hₐw σSq σSq₀ μ Pmax εw S B p d ↔
      (∀ k : Fin K, 0 ≤ p k) ∧
      totalTransmitPower p ≤ Pmax ∧
      1 - εw ≤ minTotalErrorRatePaperFormula σSq₀ μ (totalTransmitPower p) hₐw ∧
      (∀ k : Fin K, S / B ≤ d k * nomaAchievableRateBits h p σSq k) :=
  Iff.rfl

/-- First-order Taylor concave lower bound (14) on user `k`'s PD-NOMA achievable rate around
reference power vector `p₀`. -/
noncomputable def scaRateLowerBound {K : ℕ} (h p₀ p : Fin K → ℝ) (σSq : ℝ) (k : Fin K) : ℝ :=
  let denom₀ := h k * nomaInterferencePower p₀ k + σSq
  Real.logb 2 (h k * (p k + nomaInterferencePower p k) + σSq) -
    Real.logb 2 denom₀ -
    ∑ j : Fin K with k < j, (h k * Real.logb 2 (Real.exp 1) / denom₀) * (p j - p₀ j)

/-- Unfolding lemma for `scaRateLowerBound`. -/
theorem scaRateLowerBound_def {K : ℕ} (h p₀ p : Fin K → ℝ) (σSq : ℝ) (k : Fin K) :
    scaRateLowerBound h p₀ p σSq k =
      Real.logb 2 (h k * (p k + nomaInterferencePower p k) + σSq) -
        Real.logb 2 (h k * nomaInterferencePower p₀ k + σSq) -
        ∑ j : Fin K with k < j,
          (h k * Real.logb 2 (Real.exp 1) / (h k * nomaInterferencePower p₀ k + σSq)) *
            (p j - p₀ j) :=
  rfl

/-- Feasibility predicate for the successive convex approximation (SCA) surrogate problem (16)
linearized around reference power allocation `p₀`. -/
def IsScaSubproblemFeasible {K : ℕ} (h : Fin K → ℝ)
    (hₐw σSq σSq₀ μ Pmax εw S B : ℝ) (p₀ p d : Fin K → ℝ) : Prop :=
  (∀ k : Fin K, 0 ≤ p k) ∧
  totalTransmitPower p ≤ Pmax ∧
  1 - εw ≤ minTotalErrorRatePaperFormula σSq₀ μ (totalTransmitPower p) hₐw ∧
  (∀ k : Fin K, S / B ≤ d k * scaRateLowerBound h p₀ p σSq k)

/-- Unfolding characterization of `IsScaSubproblemFeasible`. -/
@[simp]
theorem isScaSubproblemFeasible_iff {K : ℕ} (h : Fin K → ℝ)
    (hₐw σSq σSq₀ μ Pmax εw S B : ℝ) (p₀ p d : Fin K → ℝ) :
    IsScaSubproblemFeasible h hₐw σSq σSq₀ μ Pmax εw S B p₀ p d ↔
      (∀ k : Fin K, 0 ≤ p k) ∧
      totalTransmitPower p ≤ Pmax ∧
      1 - εw ≤ minTotalErrorRatePaperFormula σSq₀ μ (totalTransmitPower p) hₐw ∧
      (∀ k : Fin K, S / B ≤ d k * scaRateLowerBound h p₀ p σSq k) :=
  Iff.rfl

end Papers.arxiv_2205_01533

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaqib Bulla, Shahid M Shah, "Outage
   Analysis of Energy Efficiency in a Finite-Element-IRS Aided Communication System",
   arXiv:2205.08242 (v1), https://arxiv.org/abs/2205.08242. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.CDF

/-!
# System Model and Outage Problem Formulation for IRS-Aided Communication

This module formalizes the system model and outage probability problem formulation for an
intelligent reflecting surface (IRS) assisted downlink wireless communication system with $N$
passive reflecting elements, a single-antenna transmitter $T_X$, and a single-antenna receiver
$R_X$, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_08242.channelCoeff`: Complex baseband channel coefficient
  $\alpha e^{j\nu}$ with amplitude $\alpha$ and phase $\nu$.
* `Papers.arxiv_2205_08242.irsCascadeGain`: Effective cascaded complex channel gain
  $\sum_{i=1}^N h_i e^{j\phi_i} g_i$ across $N$ IRS reflecting elements.
* `Papers.arxiv_2205_08242.receivedSignal`: Received baseband signal
  $r = \left[\sum_{i=1}^N h_i e^{j\phi_i} g_i\right] s + n$.
* `Papers.arxiv_2205_08242.cascadeAmplitudeSum`: Sum of cascaded channel amplitude products
  $X = \sum_{i=1}^N \alpha_i \beta_i$.
* `Papers.arxiv_2205_08242.coherentPhaseShift`: Phase-aligning IRS configuration
  $\phi_i = -(\nu_i + \psi_i)$ that maximizes end-to-end SNR.
* `Papers.arxiv_2205_08242.irsCascadeGain_coherentPhaseShift`,
  `Papers.arxiv_2205_08242.norm_irsCascadeGain_le`,
  `Papers.arxiv_2205_08242.norm_sq_irsCascadeGain_le`,
  `Papers.arxiv_2205_08242.norm_sq_irsCascadeGain_coherentPhaseShift`: Coherent phase alignment
  achieves the maximum cascaded channel power $\left(\sum_{i=1}^N \alpha_i \beta_i\right)^2$.
* `Papers.arxiv_2205_08242.avgSNR` and `Papers.arxiv_2205_08242.maxEndToEndSNR`: Average SNR
  $\bar{\gamma} = p / N_0$ and maximum end-to-end SNR
  $\zeta = \frac{p}{N_0}\left(\sum_{i=1}^N \alpha_i \beta_i\right)^2$.
* `Papers.arxiv_2205_08242.totalPower`, `Papers.arxiv_2205_08242.achievableRate`, and
  `Papers.arxiv_2205_08242.energyEfficiency`: Total power consumption
  $P_T = p + P_c + P_{\mathrm{IRS}}$, achievable spectral efficiency $\log_2(1 + \zeta)$, and
  system energy efficiency $\eta_{\mathrm{EE}} = \log_2(1 + \zeta) / P_T$.
* `Papers.arxiv_2205_08242.eeOutageProb` and `Papers.arxiv_2205_08242.rateOutageProb`: Outage
  probability of energy efficiency $P_{\mathrm{out}}(\eta_{\mathrm{th}})$ and rate outage
  probability $P_{\mathrm{out}}(R_{\mathrm{th}})$, together with their SNR-threshold formulations.
* `Papers.arxiv_2205_08242.rateOutagePowerProfile` and
  `Papers.arxiv_2205_08242.eeOutagePowerProfile`: Transmit power outage profiles $P^R$ and
  $P^{\mathrm{EE}}$.
* `Papers.arxiv_2205_08242.outageThresholdQ`,
  `Papers.arxiv_2205_08242.eeOutageProb_eq_prob_sum_lt_sqrt_Q`, and
  `Papers.arxiv_2205_08242.eeOutageProb_eq_cdf_sqrt_Q`: Reduction of the energy efficiency
  outage probability to the cumulative distribution function $F_X(\sqrt{Q})$ at threshold
  $Q = (2^{P_T \eta_{\mathrm{th}}} - 1) / \bar{\gamma}$.

## Source correspondence

* Section II ("System model and Problem formulation", lines 160–235 of `Outage_IRS_EE.tex`):
  * Equation (1) (lines 161–173): `channelCoeff`, `irsCascadeGain`, `receivedSignal`.
  * Coherent beamforming derivation of Equation (2) (lines 168–186): `coherentPhaseShift`,
    `irsCascadeGain_coherentPhaseShift`, `norm_irsCascadeGain_le`, `norm_sq_irsCascadeGain_le`,
    `norm_sq_irsCascadeGain_coherentPhaseShift`.
  * Equation (2) (lines 183–187): `avgSNR`, `maxEndToEndSNR`,
    `maxEndToEndSNR_eq_avgSNR_mul_sq`.
  * Equation (3) (lines 188–199): `totalPower`, `achievableRate`, `energyEfficiency`,
    `energyEfficiency_eq_achievableRate_div_totalPower`.
  * Equations (4)–(6) (lines 194–210): `eeOutageProb`, `rateOutageProb`,
    `eeOutageProb_eq_prob_rate_div_totalPower_lt`, `achievableRate_lt_iff`,
    `rateOutageProb_eq_prob_snr_lt`, `energyEfficiency_lt_iff`, `eeOutageProb_eq_prob_snr_lt`.
  * Equations (7)–(8) (lines 211–215): `rateOutagePowerProfile`, `eeOutagePowerProfile`,
    `mem_rateOutagePowerProfile_iff_achievableRate_lt`,
    `mem_eeOutagePowerProfile_iff_energyEfficiency_lt`.
  * Outage threshold $Q$ and CDF reduction (lines 226–235): `cascadeAmplitudeSum`,
    `outageThresholdQ`, `energyEfficiency_lt_iff_sq_lt_outageThresholdQ`,
    `energyEfficiency_lt_iff_sum_lt_sqrt_outageThresholdQ`, `eeOutageProb_eq_prob_sq_lt_Q`,
    `eeOutageProb_eq_prob_sum_lt_sqrt_Q`, `eeOutageProb_eq_cdf_sqrt_Q`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_08242

open MeasureTheory ProbabilityTheory Complex
open scoped BigOperators Real

/-! ### Complex Baseband IRS Signal Model and Coherent Phase Alignment -/

/-- Complex baseband channel coefficient $\alpha e^{j\nu}$ with amplitude $\alpha$ and phase
$\nu$. -/
def channelCoeff (α ν : ℝ) : ℂ :=
  (α : ℂ) * Complex.exp ((ν : ℂ) * Complex.I)

/-- Definitional expansion of `channelCoeff`. -/
theorem channelCoeff_def (α ν : ℝ) :
    channelCoeff α ν = (α : ℂ) * Complex.exp ((ν : ℂ) * Complex.I) := by
  rfl

/-- The complex norm of a channel coefficient $\alpha e^{j\nu}$ equals $|\alpha|$. -/
theorem norm_channelCoeff (α ν : ℝ) : ‖channelCoeff α ν‖ = |α| := by
  rw [channelCoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- For non-negative amplitude $\alpha \ge 0$, the norm of the channel coefficient
$\alpha e^{j\nu}$ is $\alpha$. -/
@[simp, grind =]
theorem norm_channelCoeff_of_nonneg {α : ℝ} (hα : 0 ≤ α) (ν : ℝ) :
    ‖channelCoeff α ν‖ = α := by
  rw [norm_channelCoeff, abs_of_nonneg hα]

/-- Effective cascaded complex channel gain $\sum_{i=1}^N h_i e^{j\phi_i} g_i$ of an $N$-element
intelligent reflecting surface with transmitter-to-IRS channels $h_i$, IRS phase shifts $\phi_i$,
and IRS-to-receiver channels $g_i$. -/
def irsCascadeGain {N : ℕ} (h g : Fin N → ℂ) (ϕ : Fin N → ℝ) : ℂ :=
  ∑ i : Fin N, h i * Complex.exp ((ϕ i : ℂ) * Complex.I) * g i

/-- Definitional expansion of `irsCascadeGain`. -/
theorem irsCascadeGain_def {N : ℕ} (h g : Fin N → ℂ) (ϕ : Fin N → ℝ) :
    irsCascadeGain h g ϕ = ∑ i : Fin N, h i * Complex.exp ((ϕ i : ℂ) * Complex.I) * g i := by
  rfl

/-- Baseband signal $r = \left[\sum_{i=1}^N h_i e^{j\phi_i} g_i\right] s + n$ received at the
destination in an $N$-element IRS-assisted downlink communication system, where $s$ is the
transmitted symbol and $n$ is the additive receiver noise. -/
def receivedSignal {N : ℕ} (h g : Fin N → ℂ) (ϕ : Fin N → ℝ) (s n : ℂ) : ℂ :=
  irsCascadeGain h g ϕ * s + n

/-- Definitional expansion of `receivedSignal`. -/
theorem receivedSignal_def {N : ℕ} (h g : Fin N → ℂ) (ϕ : Fin N → ℝ) (s n : ℂ) :
    receivedSignal h g ϕ s n = irsCascadeGain h g ϕ * s + n := by
  rfl

/-- Sum of cascaded channel amplitude products $X = \sum_{i=1}^N \alpha_i \beta_i$ across the $N$
IRS reflecting elements. -/
def cascadeAmplitudeSum {N : ℕ} (α β : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, α i * β i

/-- Definitional expansion of `cascadeAmplitudeSum`. -/
theorem cascadeAmplitudeSum_def {N : ℕ} (α β : Fin N → ℝ) :
    cascadeAmplitudeSum α β = ∑ i : Fin N, α i * β i := by
  rfl

/-- The cascaded amplitude sum $\sum_{i=1}^N \alpha_i \beta_i$ is non-negative when all channel
amplitudes $\alpha_i$ and $\beta_i$ are non-negative. -/
theorem cascadeAmplitudeSum_nonneg {N : ℕ} {α β : Fin N → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ i, 0 ≤ β i) :
    0 ≤ cascadeAmplitudeSum α β :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hα i) (hβ i)

/-- For zero IRS elements ($N = 0$), the cascaded amplitude sum is zero. -/
@[simp, grind =]
theorem cascadeAmplitudeSum_zero (α β : Fin 0 → ℝ) :
    cascadeAmplitudeSum α β = 0 := by
  simp [cascadeAmplitudeSum]

/-- Coherent IRS phase shift profile $\phi_i = -(\nu_i + \psi_i)$ that cancels the cascaded
channel phases $\nu_i$ and $\psi_i$ at each reflecting element. -/
def coherentPhaseShift {N : ℕ} (ν ψ : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ -(ν i + ψ i)

/-- Definitional expansion of `coherentPhaseShift`. -/
theorem coherentPhaseShift_def {N : ℕ} (ν ψ : Fin N → ℝ) :
    coherentPhaseShift ν ψ = fun i ↦ -(ν i + ψ i) := by
  rfl

/-- Evaluation of `coherentPhaseShift` at reflecting element $i$. -/
@[simp, grind =]
theorem coherentPhaseShift_apply {N : ℕ} (ν ψ : Fin N → ℝ) (i : Fin N) :
    coherentPhaseShift ν ψ i = -(ν i + ψ i) := by
  rfl

/-- Under coherent phase alignment $\phi_i = -(\nu_i + \psi_i)$, the cascaded complex channel gain
equals the real cascaded amplitude sum $\sum_{i=1}^N \alpha_i \beta_i$. -/
theorem irsCascadeGain_coherentPhaseShift {N : ℕ} (α ν β ψ : Fin N → ℝ) :
    irsCascadeGain (fun i ↦ channelCoeff (α i) (ν i)) (fun i ↦ channelCoeff (β i) (ψ i))
      (coherentPhaseShift ν ψ) = (cascadeAmplitudeSum α β : ℂ) := by
  rw [irsCascadeGain, cascadeAmplitudeSum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [channelCoeff, coherentPhaseShift_apply, Complex.ofReal_neg, Complex.ofReal_add,
    Complex.ofReal_mul]
  calc
    (α i : ℂ) * Complex.exp ((ν i : ℂ) * Complex.I) *
        Complex.exp (-((ν i : ℂ) + (ψ i : ℂ)) * Complex.I) *
        ((β i : ℂ) * Complex.exp ((ψ i : ℂ) * Complex.I))
      = (α i : ℂ) * (β i : ℂ) *
          (Complex.exp ((ν i : ℂ) * Complex.I) *
            Complex.exp (-((ν i : ℂ) + (ψ i : ℂ)) * Complex.I) *
            Complex.exp ((ψ i : ℂ) * Complex.I)) := by ring
    _ = (α i : ℂ) * (β i : ℂ) * Complex.exp 0 := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 2
      ring
    _ = (α i : ℂ) * (β i : ℂ) := by rw [Complex.exp_zero, mul_one]

/-- By the triangle inequality, for any IRS phase shift vector $\phi$, the magnitude of the
cascaded channel gain is bounded above by the cascaded amplitude sum
$\sum_{i=1}^N \alpha_i \beta_i$. -/
theorem norm_irsCascadeGain_le {N : ℕ} {α β : Fin N → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ i, 0 ≤ β i) (ν ψ ϕ : Fin N → ℝ) :
    ‖irsCascadeGain (fun i ↦ channelCoeff (α i) (ν i))
      (fun i ↦ channelCoeff (β i) (ψ i)) ϕ‖ ≤ cascadeAmplitudeSum α β := by
  rw [irsCascadeGain, cascadeAmplitudeSum]
  refine (norm_sum_le Finset.univ _).trans ?_
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [norm_mul, norm_mul, norm_channelCoeff_of_nonneg (hα i),
    Complex.norm_exp_ofReal_mul_I, norm_channelCoeff_of_nonneg (hβ i), mul_one]

/-- For any IRS phase shift vector $\phi$, the squared magnitude of the cascaded channel gain is at
most $\left(\sum_{i=1}^N \alpha_i \beta_i\right)^2$. -/
theorem norm_sq_irsCascadeGain_le {N : ℕ} {α β : Fin N → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ i, 0 ≤ β i) (ν ψ ϕ : Fin N → ℝ) :
    ‖irsCascadeGain (fun i ↦ channelCoeff (α i) (ν i))
      (fun i ↦ channelCoeff (β i) (ψ i)) ϕ‖ ^ 2 ≤ (cascadeAmplitudeSum α β) ^ 2 := by
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_irsCascadeGain_le hα hβ ν ψ ϕ) 2

/-- Coherent phase alignment achieves the maximum squared cascaded channel gain
$\left(\sum_{i=1}^N \alpha_i \beta_i\right)^2$. -/
theorem norm_sq_irsCascadeGain_coherentPhaseShift {N : ℕ} (α ν β ψ : Fin N → ℝ) :
    ‖irsCascadeGain (fun i ↦ channelCoeff (α i) (ν i))
      (fun i ↦ channelCoeff (β i) (ψ i)) (coherentPhaseShift ν ψ)‖ ^ 2 =
      (cascadeAmplitudeSum α β) ^ 2 := by
  rw [irsCascadeGain_coherentPhaseShift, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-! ### Average SNR and Maximum End-to-End SNR -/

/-- Average transmit signal-to-noise ratio $\bar{\gamma} = p / N_0$, where $p$ is the average
transmit symbol power and $N_0$ is the receiver noise variance. -/
def avgSNR (p N₀ : ℝ) : ℝ :=
  p / N₀

/-- Definitional expansion of `avgSNR`. -/
theorem avgSNR_def (p N₀ : ℝ) : avgSNR p N₀ = p / N₀ := by
  rfl

/-- The average SNR $\bar{\gamma} = p / N_0$ is strictly positive when transmit power $p > 0$ and
noise variance $N_0 > 0$. -/
theorem avgSNR_pos {p N₀ : ℝ} (hp : 0 < p) (hN₀ : 0 < N₀) : 0 < avgSNR p N₀ :=
  div_pos hp hN₀

/-- The average SNR $\bar{\gamma} = p / N_0$ is non-negative when $p \ge 0$ and $N_0 \ge 0$. -/
theorem avgSNR_nonneg {p N₀ : ℝ} (hp : 0 ≤ p) (hN₀ : 0 ≤ N₀) : 0 ≤ avgSNR p N₀ :=
  div_nonneg hp hN₀

/-- Maximum end-to-end signal-to-noise ratio
$\zeta = \frac{p}{N_0}\left(\sum_{i=1}^N \alpha_i \beta_i\right)^2$ of the $N$-element
IRS-assisted communication link under coherent phase alignment. -/
def maxEndToEndSNR {N : ℕ} (p N₀ : ℝ) (α β : Fin N → ℝ) : ℝ :=
  (p / N₀) * (cascadeAmplitudeSum α β) ^ 2

/-- Definitional expansion of `maxEndToEndSNR`. -/
theorem maxEndToEndSNR_def {N : ℕ} (p N₀ : ℝ) (α β : Fin N → ℝ) :
    maxEndToEndSNR p N₀ α β = (p / N₀) * (cascadeAmplitudeSum α β) ^ 2 := by
  rfl

/-- The maximum end-to-end SNR factors as $\zeta = \bar{\gamma}\left(\sum_{i=1}^N \alpha_i
\beta_i\right)^2$. -/
theorem maxEndToEndSNR_eq_avgSNR_mul_sq {N : ℕ} (p N₀ : ℝ) (α β : Fin N → ℝ) :
    maxEndToEndSNR p N₀ α β = avgSNR p N₀ * (cascadeAmplitudeSum α β) ^ 2 := by
  rfl

/-- The maximum end-to-end SNR $\zeta$ is non-negative for non-negative transmit power $p \ge 0$
and positive noise variance $N_0 > 0$. -/
theorem maxEndToEndSNR_nonneg {N : ℕ} {p N₀ : ℝ} (hp : 0 ≤ p) (hN₀ : 0 < N₀)
    (α β : Fin N → ℝ) : 0 ≤ maxEndToEndSNR p N₀ α β :=
  mul_nonneg (div_nonneg hp hN₀.le) (sq_nonneg _)

/-! ### Total Power Consumption, Achievable Rate, and Energy Efficiency -/

/-- Total power consumption $P_T = p + P_c + P_{\mathrm{IRS}}$ of the IRS-assisted downlink system,
combining transmit power $p$, transmitter static circuit power $P_c$, and IRS static hardware power
$P_{\mathrm{IRS}}$. -/
def totalPower (p P_c P_IRS : ℝ) : ℝ :=
  p + P_c + P_IRS

/-- Definitional expansion of `totalPower`. -/
theorem totalPower_def (p P_c P_IRS : ℝ) :
    totalPower p P_c P_IRS = p + P_c + P_IRS := by
  rfl

/-- Total power consumption $P_T = p + P_c + P_{\mathrm{IRS}}$ is strictly positive when transmit
power $p > 0$ and static hardware powers $P_c, P_{\mathrm{IRS}} \ge 0$. -/
theorem totalPower_pos {p P_c P_IRS : ℝ} (hp : 0 < p) (hPc : 0 ≤ P_c) (hPIRS : 0 ≤ P_IRS) :
    0 < totalPower p P_c P_IRS := by
  rw [totalPower]
  linarith

/-- Achievable spectral efficiency (data rate over unit bandwidth) $\log_2(1 + \zeta)$ at
end-to-end SNR $\zeta$. -/
def achievableRate (ζ : ℝ) : ℝ :=
  Real.logb 2 (1 + ζ)

/-- Definitional expansion of `achievableRate`. -/
theorem achievableRate_def (ζ : ℝ) : achievableRate ζ = Real.logb 2 (1 + ζ) := by
  rfl

/-- The achievable rate $\log_2(1 + \zeta)$ is non-negative whenever the SNR $\zeta \ge 0$. -/
theorem achievableRate_nonneg {ζ : ℝ} (hζ : 0 ≤ ζ) : 0 ≤ achievableRate ζ :=
  Real.logb_nonneg (by norm_num) (by linarith)

/-- System energy efficiency
$\eta_{\mathrm{EE}} = \frac{\log_2\left(1 + \bar{\gamma}\left(\sum_{i=1}^N \alpha_i
\beta_i\right)^2\right)}{p + P_c + P_{\mathrm{IRS}}}$ measured in bits/Hz/Joule. -/
def energyEfficiency {N : ℕ} (p N₀ P_c P_IRS : ℝ) (α β : Fin N → ℝ) : ℝ :=
  Real.logb 2 (1 + avgSNR p N₀ * (cascadeAmplitudeSum α β) ^ 2) / totalPower p P_c P_IRS

/-- Definitional expansion of `energyEfficiency`. -/
theorem energyEfficiency_def {N : ℕ} (p N₀ P_c P_IRS : ℝ) (α β : Fin N → ℝ) :
    energyEfficiency p N₀ P_c P_IRS α β =
      Real.logb 2 (1 + avgSNR p N₀ * (cascadeAmplitudeSum α β) ^ 2) / totalPower p P_c P_IRS := by
  rfl

/-- Energy efficiency is the ratio of the achievable rate $\log_2(1 + \zeta)$ to the total power
consumption $P_T$. -/
theorem energyEfficiency_eq_achievableRate_div_totalPower {N : ℕ} (p N₀ P_c P_IRS : ℝ)
    (α β : Fin N → ℝ) :
    energyEfficiency p N₀ P_c P_IRS α β =
      achievableRate (maxEndToEndSNR p N₀ α β) / totalPower p P_c P_IRS := by
  rfl

/-- Energy efficiency $\eta_{\mathrm{EE}}$ is non-negative when $p \ge 0$, $N_0 > 0$, and
$P_T \ge 0$. -/
theorem energyEfficiency_nonneg {N : ℕ} {p N₀ P_c P_IRS : ℝ}
    (hp : 0 ≤ p) (hN₀ : 0 < N₀) (hPT : 0 ≤ totalPower p P_c P_IRS) (α β : Fin N → ℝ) :
    0 ≤ energyEfficiency p N₀ P_c P_IRS α β := by
  rw [energyEfficiency_eq_achievableRate_div_totalPower]
  exact div_nonneg (achievableRate_nonneg (maxEndToEndSNR_nonneg hp hN₀ α β)) hPT

/-! ### Outage Probability of Energy Efficiency and Rate Outage Probability -/

/-- Outage probability of energy efficiency
$P_{\mathrm{out}}(\eta_{\mathrm{th}}) = P(\eta_{\mathrm{EE}} < \eta_{\mathrm{th}})$ for a target
energy efficiency threshold $\eta_{\mathrm{th}}$ on a probability space $(\Omega, P)$. -/
def eeOutageProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {N : ℕ}
    (p N₀ P_c P_IRS : ℝ) (α β : Fin N → Ω → ℝ) (η_th : ℝ) : ℝ :=
  P.real {ω | energyEfficiency p N₀ P_c P_IRS (fun i ↦ α i ω) (fun i ↦ β i ω) < η_th}

/-- Definitional expansion of `eeOutageProb`. -/
theorem eeOutageProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {N : ℕ}
    (p N₀ P_c P_IRS : ℝ) (α β : Fin N → Ω → ℝ) (η_th : ℝ) :
    eeOutageProb P p N₀ P_c P_IRS α β η_th =
      P.real {ω | energyEfficiency p N₀ P_c P_IRS (fun i ↦ α i ω) (fun i ↦ β i ω) < η_th} := by
  rfl

/-- Outage probability of energy efficiency expressed directly in terms of the ratio
$\log_2(1 + \zeta) / P_T < \eta_{\mathrm{th}}$. -/
theorem eeOutageProb_eq_prob_rate_div_totalPower_lt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {N : ℕ} (p N₀ P_c P_IRS : ℝ) (α β : Fin N → Ω → ℝ) (η_th : ℝ) :
    eeOutageProb P p N₀ P_c P_IRS α β η_th =
      P.real {ω | achievableRate (maxEndToEndSNR p N₀ (fun i ↦ α i ω) (fun i ↦ β i ω)) /
        totalPower p P_c P_IRS < η_th} := by
  rfl

/-- Conventional rate outage probability
$P_{\mathrm{out}}(R_{\mathrm{th}}) = P(\log_2(1 + \zeta) < R_{\mathrm{th}})$ for a target rate
threshold $R_{\mathrm{th}}$ on a probability space $(\Omega, P)$. -/
def rateOutageProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {N : ℕ}
    (p N₀ : ℝ) (α β : Fin N → Ω → ℝ) (R_th : ℝ) : ℝ :=
  P.real {ω | achievableRate (maxEndToEndSNR p N₀ (fun i ↦ α i ω) (fun i ↦ β i ω)) < R_th}

/-- Definitional expansion of `rateOutageProb`. -/
theorem rateOutageProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {N : ℕ}
    (p N₀ : ℝ) (α β : Fin N → Ω → ℝ) (R_th : ℝ) :
    rateOutageProb P p N₀ α β R_th =
      P.real {ω | achievableRate (maxEndToEndSNR p N₀ (fun i ↦ α i ω) (fun i ↦ β i ω)) < R_th} := by
  rfl

/-- For $\zeta > -1$, the achievable rate $\log_2(1 + \zeta)$ is strictly below $R_{\mathrm{th}}$
if and only if $\zeta < 2^{R_{\mathrm{th}}} - 1$. -/
theorem achievableRate_lt_iff {ζ R_th : ℝ} (hζ : -1 < ζ) :
    achievableRate ζ < R_th ↔ ζ < (2 : ℝ) ^ R_th - 1 := by
  rw [achievableRate, Real.logb_lt_iff_lt_rpow (by norm_num) (by linarith),
    lt_sub_iff_add_lt']

/-- Equivalence between the rate outage probability $P(\log_2(1 + \zeta) < R_{\mathrm{th}})$ and
the SNR threshold probability $P(\zeta < 2^{R_{\mathrm{th}}} - 1)$. -/
theorem rateOutageProb_eq_prob_snr_lt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {N : ℕ}
    {p N₀ : ℝ} (hp : 0 ≤ p) (hN₀ : 0 < N₀) (α β : Fin N → Ω → ℝ) (R_th : ℝ) :
    rateOutageProb P p N₀ α β R_th =
      P.real {ω | maxEndToEndSNR p N₀ (fun i ↦ α i ω) (fun i ↦ β i ω) < (2 : ℝ) ^ R_th - 1} := by
  rw [rateOutageProb]
  congr 1
  ext ω
  have hζ : -1 < maxEndToEndSNR p N₀ (fun i ↦ α i ω) (fun i ↦ β i ω) := by
    linarith [maxEndToEndSNR_nonneg hp hN₀ (fun i ↦ α i ω) (fun i ↦ β i ω)]
  exact achievableRate_lt_iff hζ

/-- For $p \ge 0$, $N_0 > 0$, and $P_T > 0$, the energy efficiency $\eta_{\mathrm{EE}}$ is strictly
below $\eta_{\mathrm{th}}$ if and only if $\zeta < 2^{\eta_{\mathrm{th}} P_T} - 1$. -/
theorem energyEfficiency_lt_iff {N : ℕ} {p N₀ P_c P_IRS η_th : ℝ} {α β : Fin N → ℝ}
    (hp : 0 ≤ p) (hN₀ : 0 < N₀) (hPT : 0 < totalPower p P_c P_IRS) :
    energyEfficiency p N₀ P_c P_IRS α β < η_th ↔
      maxEndToEndSNR p N₀ α β < (2 : ℝ) ^ (η_th * totalPower p P_c P_IRS) - 1 := by
  have hζ : -1 < maxEndToEndSNR p N₀ α β := by
    linarith [maxEndToEndSNR_nonneg hp hN₀ α β]
  rw [energyEfficiency_eq_achievableRate_div_totalPower, div_lt_iff₀ hPT,
    achievableRate_lt_iff hζ]

/-- Equivalence between the energy efficiency outage probability
$P(\eta_{\mathrm{EE}} < \eta_{\mathrm{th}})$ and the SNR threshold probability
$P(\zeta < 2^{\eta_{\mathrm{th}} P_T} - 1)$. -/
theorem eeOutageProb_eq_prob_snr_lt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {N : ℕ}
    {p N₀ P_c P_IRS : ℝ} (hp : 0 ≤ p) (hN₀ : 0 < N₀) (hPT : 0 < totalPower p P_c P_IRS)
    (α β : Fin N → Ω → ℝ) (η_th : ℝ) :
    eeOutageProb P p N₀ P_c P_IRS α β η_th =
      P.real {ω | maxEndToEndSNR p N₀ (fun i ↦ α i ω) (fun i ↦ β i ω) <
        (2 : ℝ) ^ (η_th * totalPower p P_c P_IRS) - 1} := by
  rw [eeOutageProb]
  congr 1
  ext ω
  exact energyEfficiency_lt_iff hp hN₀ hPT

/-! ### Rate Outage and Energy Efficiency Outage Power Profiles -/

/-- Rate outage power profile $P^R = \{p \in \mathbb{R} : \zeta < 2^{R_{\mathrm{th}}} - 1\}$ for a
given channel realization and target rate threshold $R_{\mathrm{th}}$. -/
def rateOutagePowerProfile {N : ℕ} (N₀ : ℝ) (α β : Fin N → ℝ) (R_th : ℝ) : Set ℝ :=
  {p : ℝ | maxEndToEndSNR p N₀ α β < (2 : ℝ) ^ R_th - 1}

/-- Definitional expansion of `rateOutagePowerProfile`. -/
theorem rateOutagePowerProfile_def {N : ℕ} (N₀ : ℝ) (α β : Fin N → ℝ) (R_th : ℝ) :
    rateOutagePowerProfile N₀ α β R_th =
      {p : ℝ | maxEndToEndSNR p N₀ α β < (2 : ℝ) ^ R_th - 1} := by
  rfl

/-- Membership characterization for `rateOutagePowerProfile`. -/
@[simp, grind =]
theorem mem_rateOutagePowerProfile_iff {N : ℕ} {N₀ : ℝ} {α β : Fin N → ℝ} {R_th p : ℝ} :
    p ∈ rateOutagePowerProfile N₀ α β R_th ↔
      maxEndToEndSNR p N₀ α β < (2 : ℝ) ^ R_th - 1 := by
  exact Iff.rfl

/-- For non-negative transmit power $p \ge 0$ and noise variance $N_0 > 0$, a power level $p$ lies
in the rate outage power profile $P^R$ if and only if the achievable rate is below
$R_{\mathrm{th}}$. -/
theorem mem_rateOutagePowerProfile_iff_achievableRate_lt {N : ℕ} {N₀ : ℝ} {α β : Fin N → ℝ}
    {R_th p : ℝ} (hp : 0 ≤ p) (hN₀ : 0 < N₀) :
    p ∈ rateOutagePowerProfile N₀ α β R_th ↔
      achievableRate (maxEndToEndSNR p N₀ α β) < R_th := by
  have hζ : -1 < maxEndToEndSNR p N₀ α β := by
    linarith [maxEndToEndSNR_nonneg hp hN₀ α β]
  rw [mem_rateOutagePowerProfile_iff, ← achievableRate_lt_iff hζ]

/-- Energy efficiency outage power profile
$P^{\mathrm{EE}} = \{p \in \mathbb{R} : \zeta < 2^{\eta_{\mathrm{th}} P_T} - 1\}$ for a given
channel realization and target energy efficiency threshold $\eta_{\mathrm{th}}$. -/
def eeOutagePowerProfile {N : ℕ} (N₀ P_c P_IRS : ℝ) (α β : Fin N → ℝ) (η_th : ℝ) : Set ℝ :=
  {p : ℝ | maxEndToEndSNR p N₀ α β < (2 : ℝ) ^ (η_th * totalPower p P_c P_IRS) - 1}

/-- Definitional expansion of `eeOutagePowerProfile`. -/
theorem eeOutagePowerProfile_def {N : ℕ} (N₀ P_c P_IRS : ℝ) (α β : Fin N → ℝ) (η_th : ℝ) :
    eeOutagePowerProfile N₀ P_c P_IRS α β η_th =
      {p : ℝ | maxEndToEndSNR p N₀ α β < (2 : ℝ) ^ (η_th * totalPower p P_c P_IRS) - 1} := by
  rfl

/-- Membership characterization for `eeOutagePowerProfile`. -/
@[simp, grind =]
theorem mem_eeOutagePowerProfile_iff {N : ℕ} {N₀ P_c P_IRS : ℝ} {α β : Fin N → ℝ}
    {η_th p : ℝ} :
    p ∈ eeOutagePowerProfile N₀ P_c P_IRS α β η_th ↔
      maxEndToEndSNR p N₀ α β < (2 : ℝ) ^ (η_th * totalPower p P_c P_IRS) - 1 := by
  exact Iff.rfl

/-- For non-negative transmit power $p \ge 0$, positive noise variance $N_0 > 0$, and positive
total power $P_T > 0$, a power level $p$ lies in the energy efficiency outage power profile
$P^{\mathrm{EE}}$ if and only if $\eta_{\mathrm{EE}} < \eta_{\mathrm{th}}$. -/
theorem mem_eeOutagePowerProfile_iff_energyEfficiency_lt {N : ℕ} {N₀ P_c P_IRS : ℝ}
    {α β : Fin N → ℝ} {η_th p : ℝ} (hp : 0 ≤ p) (hN₀ : 0 < N₀)
    (hPT : 0 < totalPower p P_c P_IRS) :
    p ∈ eeOutagePowerProfile N₀ P_c P_IRS α β η_th ↔
      energyEfficiency p N₀ P_c P_IRS α β < η_th := by
  rw [mem_eeOutagePowerProfile_iff, ← energyEfficiency_lt_iff hp hN₀ hPT]

/-! ### Normalized Outage Threshold $Q$ and Reduction to the CDF of $X$ -/

/-- Normalized energy efficiency outage threshold
$Q = \frac{2^{P_T \eta_{\mathrm{th}}} - 1}{\bar{\gamma}}$ for the squared cascaded amplitude sum
$X^2 = \left(\sum_{i=1}^N \alpha_i \beta_i\right)^2$. -/
def outageThresholdQ (p N₀ P_c P_IRS η_th : ℝ) : ℝ :=
  ((2 : ℝ) ^ (totalPower p P_c P_IRS * η_th) - 1) / avgSNR p N₀

/-- Definitional expansion of `outageThresholdQ`. -/
theorem outageThresholdQ_def (p N₀ P_c P_IRS η_th : ℝ) :
    outageThresholdQ p N₀ P_c P_IRS η_th =
      ((2 : ℝ) ^ (totalPower p P_c P_IRS * η_th) - 1) / avgSNR p N₀ := by
  rfl

/-- The normalized outage threshold $Q$ is non-negative when $p > 0$, $N_0 > 0$, $P_T \ge 0$, and
$\eta_{\mathrm{th}} \ge 0$. -/
theorem outageThresholdQ_nonneg {p N₀ P_c P_IRS η_th : ℝ}
    (hp : 0 < p) (hN₀ : 0 < N₀) (hPT : 0 ≤ totalPower p P_c P_IRS) (hη : 0 ≤ η_th) :
    0 ≤ outageThresholdQ p N₀ P_c P_IRS η_th := by
  rw [outageThresholdQ]
  refine div_nonneg ?_ (avgSNR_pos hp hN₀).le
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (totalPower p P_c P_IRS * η_th) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg hPT hη)
  linarith

/-- The normalized outage threshold $Q$ is strictly positive when $p > 0$, $N_0 > 0$, $P_T > 0$,
and $\eta_{\mathrm{th}} > 0$. -/
theorem outageThresholdQ_pos {p N₀ P_c P_IRS η_th : ℝ}
    (hp : 0 < p) (hN₀ : 0 < N₀) (hPT : 0 < totalPower p P_c P_IRS) (hη : 0 < η_th) :
    0 < outageThresholdQ p N₀ P_c P_IRS η_th := by
  rw [outageThresholdQ]
  refine div_pos ?_ (avgSNR_pos hp hN₀)
  have h1 : (1 : ℝ) < (2 : ℝ) ^ (totalPower p P_c P_IRS * η_th) :=
    Real.one_lt_rpow (by norm_num) (mul_pos hPT hη)
  linarith

/-- Pointwise equivalence between energy efficiency outage $\eta_{\mathrm{EE}} < \eta_{\mathrm{th}}$
and the squared cascaded amplitude event $\left(\sum_{i=1}^N \alpha_i \beta_i\right)^2 < Q$. -/
theorem energyEfficiency_lt_iff_sq_lt_outageThresholdQ {N : ℕ} {p N₀ P_c P_IRS η_th : ℝ}
    {α β : Fin N → ℝ} (hp : 0 < p) (hN₀ : 0 < N₀) (hPT : 0 < totalPower p P_c P_IRS) :
    energyEfficiency p N₀ P_c P_IRS α β < η_th ↔
      (cascadeAmplitudeSum α β) ^ 2 < outageThresholdQ p N₀ P_c P_IRS η_th := by
  rw [energyEfficiency_lt_iff hp.le hN₀ hPT, maxEndToEndSNR_eq_avgSNR_mul_sq,
    outageThresholdQ, mul_comm η_th (totalPower p P_c P_IRS),
    lt_div_iff₀' (avgSNR_pos hp hN₀)]

/-- Pointwise equivalence between energy efficiency outage $\eta_{\mathrm{EE}} < \eta_{\mathrm{th}}$
and the cascaded amplitude sum event $\sum_{i=1}^N \alpha_i \beta_i < \sqrt{Q}$ when the channel
amplitudes $\alpha_i, \beta_i$ are non-negative. -/
theorem energyEfficiency_lt_iff_sum_lt_sqrt_outageThresholdQ {N : ℕ} {p N₀ P_c P_IRS η_th : ℝ}
    {α β : Fin N → ℝ} (hp : 0 < p) (hN₀ : 0 < N₀) (hPT : 0 < totalPower p P_c P_IRS)
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ i, 0 ≤ β i) :
    energyEfficiency p N₀ P_c P_IRS α β < η_th ↔
      cascadeAmplitudeSum α β < √(outageThresholdQ p N₀ P_c P_IRS η_th) := by
  rw [energyEfficiency_lt_iff_sq_lt_outageThresholdQ hp hN₀ hPT]
  have hX : 0 ≤ cascadeAmplitudeSum α β := cascadeAmplitudeSum_nonneg hα hβ
  constructor
  · exact Real.lt_sqrt_of_sq_lt
  · intro h
    have hQ : 0 ≤ outageThresholdQ p N₀ P_c P_IRS η_th := by
      by_contra hQ_neg
      push Not at hQ_neg
      have hsqrt : √(outageThresholdQ p N₀ P_c P_IRS η_th) = 0 :=
        Real.sqrt_eq_zero_of_nonpos hQ_neg.le
      linarith
    calc
      (cascadeAmplitudeSum α β) ^ 2 < (√(outageThresholdQ p N₀ P_c P_IRS η_th)) ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_nonneg hX, abs_of_nonneg (Real.sqrt_nonneg _)]; exact h)
      _ = outageThresholdQ p N₀ P_c P_IRS η_th := Real.sq_sqrt hQ

/-- Outage probability of energy efficiency expressed in terms of the squared cascaded amplitude
sum event $\left(\sum_{i=1}^N \alpha_i \beta_i\right)^2 < Q$. -/
theorem eeOutageProb_eq_prob_sq_lt_Q {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {N : ℕ}
    {p N₀ P_c P_IRS : ℝ} (hp : 0 < p) (hN₀ : 0 < N₀) (hPT : 0 < totalPower p P_c P_IRS)
    (α β : Fin N → Ω → ℝ) (η_th : ℝ) :
    eeOutageProb P p N₀ P_c P_IRS α β η_th =
      P.real {ω | (cascadeAmplitudeSum (fun i ↦ α i ω) (fun i ↦ β i ω)) ^ 2 <
        outageThresholdQ p N₀ P_c P_IRS η_th} := by
  rw [eeOutageProb]
  congr 1
  ext ω
  exact energyEfficiency_lt_iff_sq_lt_outageThresholdQ hp hN₀ hPT

/-- Outage probability of energy efficiency expressed in terms of the cascaded amplitude sum event
$\sum_{i=1}^N \alpha_i \beta_i < \sqrt{Q}$ for non-negative channel amplitudes. -/
theorem eeOutageProb_eq_prob_sum_lt_sqrt_Q {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : ℕ} {p N₀ P_c P_IRS : ℝ} (hp : 0 < p) (hN₀ : 0 < N₀)
    (hPT : 0 < totalPower p P_c P_IRS) {α β : Fin N → Ω → ℝ}
    (hα : ∀ i ω, 0 ≤ α i ω) (hβ : ∀ i ω, 0 ≤ β i ω) (η_th : ℝ) :
    eeOutageProb P p N₀ P_c P_IRS α β η_th =
      P.real {ω | cascadeAmplitudeSum (fun i ↦ α i ω) (fun i ↦ β i ω) <
        √(outageThresholdQ p N₀ P_c P_IRS η_th)} := by
  rw [eeOutageProb]
  congr 1
  ext ω
  exact energyEfficiency_lt_iff_sum_lt_sqrt_outageThresholdQ hp hN₀ hPT
    (fun i ↦ hα i ω) (fun i ↦ hβ i ω)

/-- On a probability space $(\Omega, P)$, when the cascaded amplitude sum
$X = \sum_{i=1}^N \alpha_i \beta_i$ has zero point mass at $\sqrt{Q}$ (as holds for continuous
fading distributions), the energy efficiency outage probability equals the cumulative distribution
function $F_X(\sqrt{Q})$ of the law of $X$ evaluated at $\sqrt{Q}$. -/
theorem eeOutageProb_eq_cdf_sqrt_Q {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N : ℕ} {p N₀ P_c P_IRS : ℝ} (hp : 0 < p) (hN₀ : 0 < N₀)
    (hPT : 0 < totalPower p P_c P_IRS) {α β : Fin N → Ω → ℝ}
    (hα : ∀ i ω, 0 ≤ α i ω) (hβ : ∀ i ω, 0 ≤ β i ω) (η_th : ℝ)
    (hX : AEMeasurable (fun ω ↦ cascadeAmplitudeSum (fun i ↦ α i ω) (fun i ↦ β i ω)) P)
    (hAtom :
      P {ω | cascadeAmplitudeSum (fun i ↦ α i ω) (fun i ↦ β i ω) =
        √(outageThresholdQ p N₀ P_c P_IRS η_th)} = 0) :
    eeOutageProb P p N₀ P_c P_IRS α β η_th =
      ProbabilityTheory.cdf
        (P.map (fun ω ↦ cascadeAmplitudeSum (fun i ↦ α i ω) (fun i ↦ β i ω)))
        (√(outageThresholdQ p N₀ P_c P_IRS η_th)) := by
  rw [eeOutageProb_eq_prob_sum_lt_sqrt_Q P hp hN₀ hPT hα hβ η_th]
  let X : Ω → ℝ := fun ω ↦ cascadeAmplitudeSum (fun i ↦ α i ω) (fun i ↦ β i ω)
  let q : ℝ := √(outageThresholdQ p N₀ P_c P_IRS η_th)
  rw [ProbabilityTheory.cdf_eq_real (μ := P.map X) q]
  simp only [measureReal_def]
  have h_sub : (X ⁻¹' Set.Iic q) \ {ω | X ω < q} ⊆ {ω | X ω = q} := by
    intro ω hω
    simp only [Set.mem_sdiff, Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, not_lt] at hω ⊢
    exact le_antisymm hω.1 hω.2
  have h_le : {ω | X ω < q} ⊆ X ⁻¹' Set.Iic q := fun ω hω ↦ le_of_lt hω
  have h_meas_eq : P {ω | X ω < q} = P (X ⁻¹' Set.Iic q) :=
    measure_eq_measure_of_null_sdiff h_le (measure_mono_null h_sub hAtom)
  rw [h_meas_eq]
  exact congrArg ENNReal.toReal (Measure.map_apply_of_aemeasurable hX measurableSet_Iic).symm

end Papers.arxiv_2205_08242

end

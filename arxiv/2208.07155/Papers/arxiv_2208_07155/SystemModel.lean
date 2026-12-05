module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongwu Liu, Kyeong Jin Kim, Theodoros A.
   Tsiftsis, Bruno Clerckx, Kyung Sup Kwak, and H. Vincent Poor, "Cognitive Radio-Inspired
   Rate-Splitting Multiple Access for Semi-Grant-Free Transmissions", arXiv:2208.07155 (v1),
   https://arxiv.org/abs/2208.07155. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CR-RSMA-SGF System Model, SIC Rates, and Thresholds (`arXiv:2208.07155v1`)

This module formalizes Section II-A and the interference threshold framework of Section II-B of
Hongwu Liu, Kyeong Jin Kim, Theodoros A. Tsiftsis, Bruno Clerckx, Kyung Sup Kwak, and H. Vincent
Poor, *"Cognitive Radio-Inspired Rate-Splitting Multiple Access for Semi-Grant-Free Transmissions"*
(`arXiv:2208.07155v1`).

## Main declarations
* `orderedChannelGain` — `k`-th ordered channel gain `|h_k|^2` (`1 ≤ k ≤ K`) via
  `TauCeti.orderStatistic`.
* `receivedSignal`, `totalReceivedPower_eq` — superposed baseband received signal and total power.
* `sinrGFU1`, `sinrGBU`, `sinrGFU2`, `rateGBU`, `rateGFU1`, `rateGFU2`, `rateGFU` — SINRs and
  achievable rates under SIC decoding order `x_{ℓ,1} → x_0 → x_{ℓ,2}`.
* `rateGFU_add_rateGBU_eq` — full uplink MAC sum-capacity boundary identity.
* `rateOrderGFUFirstGFU_eq`, `rateOrderGBUFirstGFU_eq` — reduction of alternative SIC orders to
  NOMA decoding orders.
* `epsilon₀`, `epsilonS`, `eta₀`, `etaS`, `tauHat`, `interferenceThreshold`,
  `rateGBU_ge_iff_le_tauHat` — target SNR thresholds and broadcast interference threshold `τ`.

## Source correspondence
* `SGF_NOMA_RS_v4.2_-_Arxiv.tex` §II-A (`eq:h_order`, `eq:y`, `eq:SINR_rs1`, `eq:SINR_GB`,
  Remark 1) and §II-B (`eq:constraint1`, `eq:constraint3`, `eq:constraint4`, `eq:tau`). In the
  source file, `eq:SINR_rs1` is duplicated as the label on both (3) and (5); both SINR definitions
  are separated cleanly here.
-/

public section

noncomputable section

open Real

namespace Papers.arxiv_2208_07155

section OrderedChannels

/-- The `k`-th ordered channel gain `|h_k|^2` (`1 ≤ k ≤ K`) of `K` grant-free users, ordered
increasingly via `TauCeti.orderStatistic`. -/
def orderedChannelGain {K : ℕ} (g : Fin K → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) : ℝ :=
  TauCeti.orderStatistic ⟨k - 1, by omega⟩ g

theorem orderedChannelGain_def {K : ℕ} (g : Fin K → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    orderedChannelGain g k hk1 hkK = TauCeti.orderStatistic ⟨k - 1, by omega⟩ g := (rfl)

/-- Monotonicity of the ordered channel gains `|h_1|^2 ≤ |h_2|^2 ≤ ... ≤ |h_K|^2`. -/
theorem orderedChannelGain_mono {K : ℕ} (g : Fin K → ℝ) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁)
    (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ K) :
    orderedChannelGain g k₁ hk₁ (hk₁₂.trans hk₂) ≤
      orderedChannelGain g k₂ (hk₁.trans hk₁₂) hk₂ := by
  simp only [orderedChannelGain_def, TauCeti.orderStatistic_def]
  exact Tuple.monotone_sort g (Fin.mk_le_mk.mpr (by omega))

/-- If all unordered channel gains are nonnegative, every ordered channel gain is nonnegative. -/
theorem orderedChannelGain_nonneg {K : ℕ} {g : Fin K → ℝ} (hg : ∀ i, 0 ≤ g i)
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    0 ≤ orderedChannelGain g k hk1 hkK := by
  simp only [orderedChannelGain_def, TauCeti.orderStatistic_def]
  exact hg _

/-- Every unordered channel gain is bounded above by the greatest channel gain `|h_K|^2`. -/
theorem apply_le_orderedChannelGain_last {K : ℕ} (hK : 1 ≤ K) (g : Fin K → ℝ) (i : Fin K) :
    g i ≤ orderedChannelGain g K hK le_rfl := by
  obtain ⟨k, hk⟩ := K.exists_eq_succ_of_ne_zero (by omega)
  subst hk
  have hlast : (⟨k + 1 - 1, by omega⟩ : Fin (k + 1)) = Fin.last k := by
    ext
    simp
  rw [orderedChannelGain_def, hlast, TauCeti.orderStatistic_last]
  exact Finset.le_sup' g (Finset.mem_univ i)

end OrderedChannels

section SINRAndRates

/-- Superposed baseband received signal at the base station:
`y = √P_0 h_0 x_0 + √(α P_s) h_ℓ x_{ℓ,1} + √((1 - α) P_s) h_ℓ x_{ℓ,2} + w`. -/
def receivedSignal (P₀ P_s α : ℝ) (h₀ h_l x₀ x₁ x₂ w : ℂ) : ℂ :=
  (Real.sqrt P₀ : ℂ) * h₀ * x₀ + (Real.sqrt (α * P_s) : ℂ) * h_l * x₁ +
    (Real.sqrt ((1 - α) * P_s) : ℂ) * h_l * x₂ + w

theorem receivedSignal_def (P₀ P_s α : ℝ) (h₀ h_l x₀ x₁ x₂ w : ℂ) :
    receivedSignal P₀ P_s α h₀ h_l x₀ x₁ x₂ w =
      (Real.sqrt P₀ : ℂ) * h₀ * x₀ + (Real.sqrt (α * P_s) : ℂ) * h_l * x₁ +
        (Real.sqrt ((1 - α) * P_s) : ℂ) * h_l * x₂ + w := (rfl)

/-- Total received signal-plus-noise power `P_0 |h_0|^2 + P_s |h_ℓ|^2 + 1` after combining the
two split streams of `U_ℓ` (`α P_s + (1 - α) P_s = P_s`). -/
theorem totalReceivedPower_eq (P₀ P_s α g₀ g_l : ℝ) :
    P₀ * g₀ + α * P_s * g_l + (1 - α) * P_s * g_l + 1 = P₀ * g₀ + P_s * g_l + 1 := by
  ring

/-- Received SINR for decoding the admitted GFU's first sub-message `x_{ℓ,1}` at the first stage
of SIC under `x_{ℓ,1} → x_0 → x_{ℓ,2}`. -/
def sinrGFU1 (P₀ P_s α g₀ g_l : ℝ) : ℝ :=
  (α * P_s * g_l) / (P₀ * g₀ + (1 - α) * P_s * g_l + 1)

/-- Received SINR for decoding the GBU's signal `x_0` at the second stage of SIC under
`x_{ℓ,1} → x_0 → x_{ℓ,2}`. -/
def sinrGBU (P₀ P_s α g₀ g_l : ℝ) : ℝ :=
  (P₀ * g₀) / ((1 - α) * P_s * g_l + 1)

/-- Received SNR for decoding the admitted GFU's second sub-message `x_{ℓ,2}` at the third stage
of SIC under `x_{ℓ,1} → x_0 → x_{ℓ,2}`. -/
def sinrGFU2 (P_s α g_l : ℝ) : ℝ :=
  (1 - α) * P_s * g_l

theorem sinrGFU1_def (P₀ P_s α g₀ g_l : ℝ) :
    sinrGFU1 P₀ P_s α g₀ g_l = (α * P_s * g_l) / (P₀ * g₀ + (1 - α) * P_s * g_l + 1) := (rfl)

theorem sinrGBU_def (P₀ P_s α g₀ g_l : ℝ) :
    sinrGBU P₀ P_s α g₀ g_l = (P₀ * g₀) / ((1 - α) * P_s * g_l + 1) := (rfl)

theorem sinrGFU2_def (P_s α g_l : ℝ) :
    sinrGFU2 P_s α g_l = (1 - α) * P_s * g_l := (rfl)

/-- Achievable rate `R_0 = log_2(1 + γ_0)` (in BPCU) for the GBU under SIC order
`x_{ℓ,1} → x_0 → x_{ℓ,2}`. -/
def rateGBU (P₀ P_s α g₀ g_l : ℝ) : ℝ :=
  Real.logb 2 (1 + sinrGBU P₀ P_s α g₀ g_l)

/-- Achievable rate `R_{ℓ,1} = log_2(1 + γ_{ℓ,1})` (in BPCU) for the first GFU sub-message. -/
def rateGFU1 (P₀ P_s α g₀ g_l : ℝ) : ℝ :=
  Real.logb 2 (1 + sinrGFU1 P₀ P_s α g₀ g_l)

/-- Achievable rate `R_{ℓ,2} = log_2(1 + γ_{ℓ,2})` (in BPCU) for the second GFU sub-message. -/
def rateGFU2 (P_s α g_l : ℝ) : ℝ :=
  Real.logb 2 (1 + sinrGFU2 P_s α g_l)

/-- Total achievable rate `R_ℓ = R_{ℓ,1} + R_{ℓ,2}` (in BPCU) for the admitted GFU. -/
def rateGFU (P₀ P_s α g₀ g_l : ℝ) : ℝ :=
  rateGFU1 P₀ P_s α g₀ g_l + rateGFU2 P_s α g_l

theorem rateGBU_def (P₀ P_s α g₀ g_l : ℝ) :
    rateGBU P₀ P_s α g₀ g_l = Real.logb 2 (1 + sinrGBU P₀ P_s α g₀ g_l) := (rfl)

theorem rateGFU1_def (P₀ P_s α g₀ g_l : ℝ) :
    rateGFU1 P₀ P_s α g₀ g_l = Real.logb 2 (1 + sinrGFU1 P₀ P_s α g₀ g_l) := (rfl)

theorem rateGFU2_def (P_s α g_l : ℝ) :
    rateGFU2 P_s α g_l = Real.logb 2 (1 + sinrGFU2 P_s α g_l) := (rfl)

theorem rateGFU_def (P₀ P_s α g₀ g_l : ℝ) :
    rateGFU P₀ P_s α g₀ g_l = rateGFU1 P₀ P_s α g₀ g_l + rateGFU2 P_s α g_l := (rfl)

private lemma one_add_sinrGFU2_pos {P_s α g_l : ℝ} (hPs : 0 ≤ P_s) (hα1 : α ≤ 1)
    (hg : 0 ≤ g_l) : 0 < 1 + sinrGFU2 P_s α g_l := by
  rw [sinrGFU2_def]
  have h1 : 0 ≤ (1 - α) * P_s * g_l := by positivity
  linarith

private lemma denom_gbu_pos {P_s α g_l : ℝ} (hPs : 0 ≤ P_s) (hα1 : α ≤ 1) (hg : 0 ≤ g_l) :
    0 < (1 - α) * P_s * g_l + 1 := by
  have h1 : 0 ≤ (1 - α) * P_s * g_l := by positivity
  linarith

private lemma denom_gfu1_pos {P₀ P_s α g₀ g_l : ℝ} (hP₀ : 0 ≤ P₀) (hPs : 0 ≤ P_s)
    (hα1 : α ≤ 1) (hg₀ : 0 ≤ g₀) (hg : 0 ≤ g_l) :
    0 < P₀ * g₀ + (1 - α) * P_s * g_l + 1 := by
  have h1 : 0 ≤ P₀ * g₀ := by positivity
  have h2 : 0 ≤ (1 - α) * P_s * g_l := by positivity
  linarith

private lemma one_add_sinrGFU1_pos {P₀ P_s α g₀ g_l : ℝ} (hP₀ : 0 ≤ P₀) (hPs : 0 ≤ P_s)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hg₀ : 0 ≤ g₀) (hg : 0 ≤ g_l) :
    0 < 1 + sinrGFU1 P₀ P_s α g₀ g_l := by
  rw [sinrGFU1_def]
  have hd := denom_gfu1_pos hP₀ hPs hα1 hg₀ hg
  have hn : 0 ≤ α * P_s * g_l := by positivity
  have hdiv : 0 ≤ (α * P_s * g_l) / (P₀ * g₀ + (1 - α) * P_s * g_l + 1) :=
    div_nonneg hn hd.le
  linarith

/-- Closed-form logarithmic expression for the total GFU achievable rate `R_ℓ(α)` under SIC
decoding order `x_{ℓ,1} → x_0 → x_{ℓ,2}`:
`R_ℓ(α) = log_2((P_0 g_0 + P_s g_ℓ + 1)(1 + (1 - α) P_s g_ℓ) / (P_0 g_0 + (1 - α) P_s g_ℓ + 1))`.
-/
theorem rateGFU_eq_logb {P₀ P_s α g₀ g_l : ℝ} (hP₀ : 0 ≤ P₀) (hPs : 0 ≤ P_s)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hg₀ : 0 ≤ g₀) (hg : 0 ≤ g_l) :
    rateGFU P₀ P_s α g₀ g_l =
      Real.logb 2 (((P₀ * g₀ + P_s * g_l + 1) * (1 + (1 - α) * P_s * g_l)) /
        (P₀ * g₀ + (1 - α) * P_s * g_l + 1)) := by
  rw [rateGFU_def, rateGFU1_def, rateGFU2_def]
  have hpos1 := one_add_sinrGFU1_pos hP₀ hPs hα0 hα1 hg₀ hg
  have hpos2 := one_add_sinrGFU2_pos hPs hα1 hg
  rw [← Real.logb_mul hpos1.ne' hpos2.ne']
  congr 1
  rw [sinrGFU1_def, sinrGFU2_def]
  have hd := (denom_gfu1_pos hP₀ hPs hα1 hg₀ hg).ne'
  field_simp [hd]
  ring

/-- Sum-rate capacity boundary identity: under `x_{ℓ,1} → x_0 → x_{ℓ,2}`, for every power split
`α ∈ [0, 1]`, the sum rate `R_ℓ + R_0` equals the full two-user uplink MAC sum capacity
`log_2(1 + P_0 |h_0|^2 + P_s |h_ℓ|^2)`. -/
theorem rateGFU_add_rateGBU_eq {P₀ P_s α g₀ g_l : ℝ} (hP₀ : 0 ≤ P₀) (hPs : 0 ≤ P_s)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hg₀ : 0 ≤ g₀) (hg : 0 ≤ g_l) :
    rateGFU P₀ P_s α g₀ g_l + rateGBU P₀ P_s α g₀ g_l =
      Real.logb 2 (1 + P₀ * g₀ + P_s * g_l) := by
  rw [rateGFU_eq_logb hP₀ hPs hα0 hα1 hg₀ hg, rateGBU_def, sinrGBU_def]
  have hd1 := denom_gfu1_pos hP₀ hPs hα1 hg₀ hg
  have hd2 := denom_gbu_pos hPs hα1 hg
  have hnum1 : 0 < ((P₀ * g₀ + P_s * g_l + 1) * (1 + (1 - α) * P_s * g_l)) /
      (P₀ * g₀ + (1 - α) * P_s * g_l + 1) := by positivity
  have hnum2 : 0 < 1 + (P₀ * g₀) / ((1 - α) * P_s * g_l + 1) := by positivity
  rw [← Real.logb_mul hnum1.ne' hnum2.ne']
  congr 1
  have hd1ne := hd1.ne'
  have hd2ne := hd2.ne'
  field_simp [hd1ne, hd2ne]
  ring

/-- Achievable GFU rate under the alternative SIC decoding order `x_{ℓ,1} → x_{ℓ,2} → x_0`. -/
def rateOrderGFUFirstGFU (P₀ P_s α g₀ g_l : ℝ) : ℝ :=
  Real.logb 2 (1 + (α * P_s * g_l) / ((1 - α) * P_s * g_l + P₀ * g₀ + 1)) +
    Real.logb 2 (1 + ((1 - α) * P_s * g_l) / (P₀ * g₀ + 1))

/-- Decoding `x_{ℓ,1} → x_{ℓ,2} → x_0` yields the exact same GFU achievable rate
`log_2(1 + P_s |h_ℓ|^2 / (P_0 |h_0|^2 + 1))` as NOMA decoding `x_ℓ → x_0`, independent of
`α ∈ [0, 1]`. -/
theorem rateOrderGFUFirstGFU_eq {P₀ P_s α g₀ g_l : ℝ} (hP₀ : 0 ≤ P₀) (hPs : 0 ≤ P_s)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hg₀ : 0 ≤ g₀) (hg : 0 ≤ g_l) :
    rateOrderGFUFirstGFU P₀ P_s α g₀ g_l =
      Real.logb 2 (1 + (P_s * g_l) / (P₀ * g₀ + 1)) := by
  rw [rateOrderGFUFirstGFU]
  have hdA : 0 < (1 - α) * P_s * g_l + P₀ * g₀ + 1 := by positivity
  have hdB : 0 < P₀ * g₀ + 1 := by positivity
  have hA : 0 < 1 + (α * P_s * g_l) / ((1 - α) * P_s * g_l + P₀ * g₀ + 1) := by positivity
  have hB : 0 < 1 + ((1 - α) * P_s * g_l) / (P₀ * g₀ + 1) := by positivity
  rw [← Real.logb_mul hA.ne' hB.ne']
  congr 1
  have hdAne := hdA.ne'
  have hdBne := hdB.ne'
  field_simp [hdAne, hdBne]
  ring

/-- Achievable GFU rate under the alternative SIC decoding order `x_0 → x_{ℓ,1} → x_{ℓ,2}`. -/
def rateOrderGBUFirstGFU (P_s α g_l : ℝ) : ℝ :=
  Real.logb 2 (1 + (α * P_s * g_l) / ((1 - α) * P_s * g_l + 1)) +
    Real.logb 2 (1 + (1 - α) * P_s * g_l)

/-- Decoding `x_0 → x_{ℓ,1} → x_{ℓ,2}` yields the exact same GFU achievable rate
`log_2(1 + P_s |h_ℓ|^2)` as NOMA decoding `x_0 → x_ℓ`, independent of `α ∈ [0, 1]`. -/
theorem rateOrderGBUFirstGFU_eq {P_s α g_l : ℝ} (hPs : 0 ≤ P_s) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hg : 0 ≤ g_l) :
    rateOrderGBUFirstGFU P_s α g_l = Real.logb 2 (1 + P_s * g_l) := by
  rw [rateOrderGBUFirstGFU]
  have hd : 0 < (1 - α) * P_s * g_l + 1 := by positivity
  have hA : 0 < 1 + (α * P_s * g_l) / ((1 - α) * P_s * g_l + 1) := by positivity
  have hB : 0 < 1 + (1 - α) * P_s * g_l := by positivity
  rw [← Real.logb_mul hA.ne' hB.ne']
  congr 1
  have hdne := hd.ne'
  field_simp [hdne]
  ring

end SINRAndRates

section Thresholds

/-- SNR threshold `ε_0 = 2^{\hat R_0} - 1` corresponding to GBU target rate `\hat R_0`. -/
def epsilon₀ (R_hat_0 : ℝ) : ℝ :=
  2 ^ R_hat_0 - 1

/-- SNR threshold `ε_s = 2^{\hat R_s} - 1` corresponding to GFU target rate `\hat R_s`. -/
def epsilonS (R_hat_s : ℝ) : ℝ :=
  2 ^ R_hat_s - 1

/-- Normalized GBU SNR threshold `η_0 = ε_0 / P_0`. -/
def eta₀ (P₀ R_hat_0 : ℝ) : ℝ :=
  epsilon₀ R_hat_0 / P₀

/-- Normalized GFU SNR threshold `η_s = ε_s / P_s`. -/
def etaS (P_s R_hat_s : ℝ) : ℝ :=
  epsilonS R_hat_s / P_s

theorem epsilon₀_def (R_hat_0 : ℝ) : epsilon₀ R_hat_0 = 2 ^ R_hat_0 - 1 := (rfl)

theorem epsilonS_def (R_hat_s : ℝ) : epsilonS R_hat_s = 2 ^ R_hat_s - 1 := (rfl)

theorem eta₀_def (P₀ R_hat_0 : ℝ) : eta₀ P₀ R_hat_0 = epsilon₀ R_hat_0 / P₀ := (rfl)

theorem etaS_def (P_s R_hat_s : ℝ) : etaS P_s R_hat_s = epsilonS R_hat_s / P_s := (rfl)

/-- Positivity of `ε_0 = 2^{\hat R_0} - 1` whenever `\hat R_0 > 0`. -/
theorem epsilon₀_pos {R_hat_0 : ℝ} (hR : 0 < R_hat_0) : 0 < epsilon₀ R_hat_0 := by
  rw [epsilon₀_def, sub_pos]
  exact Real.one_lt_rpow (by norm_num) hR

/-- Positivity of `ε_s = 2^{\hat R_s} - 1` whenever `\hat R_s > 0`. -/
theorem epsilonS_pos {R_hat_s : ℝ} (hR : 0 < R_hat_s) : 0 < epsilonS R_hat_s := by
  rw [epsilonS_def, sub_pos]
  exact Real.one_lt_rpow (by norm_num) hR

/-- Positivity of `η_0 = ε_0 / P_0` whenever `P_0 > 0` and `\hat R_0 > 0`. -/
theorem eta₀_pos {P₀ R_hat_0 : ℝ} (hP₀ : 0 < P₀) (hR : 0 < R_hat_0) :
    0 < eta₀ P₀ R_hat_0 :=
  div_pos (epsilon₀_pos hR) hP₀

/-- Positivity of `η_s = ε_s / P_s` whenever `P_s > 0` and `\hat R_s > 0`. -/
theorem etaS_pos {P_s R_hat_s : ℝ} (hPs : 0 < P_s) (hR : 0 < R_hat_s) :
    0 < etaS P_s R_hat_s :=
  div_pos (epsilonS_pos hR) hPs

/-- Signed interference threshold `τ̂ = P_0 |h_0|^2 / (2^{\hat R_0} - 1) - 1`. -/
def tauHat (P₀ g₀ R_hat_0 : ℝ) : ℝ :=
  (P₀ * g₀) / epsilon₀ R_hat_0 - 1

/-- Broadcast interference threshold `τ = max(0, τ̂)`. -/
def interferenceThreshold (P₀ g₀ R_hat_0 : ℝ) : ℝ :=
  max 0 (tauHat P₀ g₀ R_hat_0)

theorem tauHat_def (P₀ g₀ R_hat_0 : ℝ) :
    tauHat P₀ g₀ R_hat_0 = (P₀ * g₀) / epsilon₀ R_hat_0 - 1 := (rfl)

theorem interferenceThreshold_def (P₀ g₀ R_hat_0 : ℝ) :
    interferenceThreshold P₀ g₀ R_hat_0 = max 0 (tauHat P₀ g₀ R_hat_0) := (rfl)

/-- Nonnegativity of the broadcast interference threshold `τ = max(0, τ̂)`. -/
theorem interferenceThreshold_nonneg (P₀ g₀ R_hat_0 : ℝ) :
    0 ≤ interferenceThreshold P₀ g₀ R_hat_0 :=
  le_max_left 0 _

/-- Equivalence between positive `τ̂` and `|h_0|^2 > η_0`. -/
theorem zero_lt_tauHat_iff {P₀ g₀ R_hat_0 : ℝ} (hP₀ : 0 < P₀) (hR₀ : 0 < R_hat_0) :
    0 < tauHat P₀ g₀ R_hat_0 ↔ eta₀ P₀ R_hat_0 < g₀ := by
  have heps : 0 < epsilon₀ R_hat_0 := epsilon₀_pos hR₀
  rw [tauHat_def, eta₀_def, sub_pos, one_lt_div heps, div_lt_iff₀' hP₀]

/-- Equivalence between `τ̂ < 0` and `|h_0|^2 < η_0`. -/
theorem tauHat_lt_zero_iff {P₀ g₀ R_hat_0 : ℝ} (hP₀ : 0 < P₀) (hR₀ : 0 < R_hat_0) :
    tauHat P₀ g₀ R_hat_0 < 0 ↔ g₀ < eta₀ P₀ R_hat_0 := by
  have heps : 0 < epsilon₀ R_hat_0 := epsilon₀_pos hR₀
  rw [tauHat_def, eta₀_def, sub_neg, div_lt_one heps, lt_div_iff₀' hP₀]

/-- Equivalence between `τ̂ ≤ 0` and `|h_0|^2 ≤ η_0`. -/
theorem tauHat_nonpos_iff {P₀ g₀ R_hat_0 : ℝ} (hP₀ : 0 < P₀) (hR₀ : 0 < R_hat_0) :
    tauHat P₀ g₀ R_hat_0 ≤ 0 ↔ g₀ ≤ eta₀ P₀ R_hat_0 := by
  rw [← not_lt, zero_lt_tauHat_iff hP₀ hR₀, not_lt]

/-- Exact GBU QoS constraint equivalence: under `x_{ℓ,1} → x_0 → x_{ℓ,2}`, `R_0 ≥ \hat R_0`
holds if and only if the residual interference `(1 - α) P_s |h_ℓ|^2` from `x_{ℓ,2}` does not
exceed `τ̂`. -/
theorem rateGBU_ge_iff_le_tauHat {P₀ P_s α g₀ g_l R_hat_0 : ℝ} (hP₀ : 0 ≤ P₀)
    (hPs : 0 ≤ P_s) (hα1 : α ≤ 1) (hg₀ : 0 ≤ g₀) (hg : 0 ≤ g_l) (hR : 0 < R_hat_0) :
    rateGBU P₀ P_s α g₀ g_l ≥ R_hat_0 ↔ (1 - α) * P_s * g_l ≤ tauHat P₀ g₀ R_hat_0 := by
  rw [rateGBU_def, sinrGBU_def, tauHat_def, epsilon₀_def]
  set u := (1 - α) * P_s * g_l
  have hu1 : 0 < u + 1 := by
    have : 0 ≤ u := by positivity
    linarith
  have heps : 0 < (2 : ℝ) ^ R_hat_0 - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hR)
  have harg : 0 < 1 + (P₀ * g₀) / (u + 1) := by positivity
  rw [ge_iff_le, Real.le_logb_iff_rpow_le (by norm_num) harg]
  have h1 : (2 : ℝ) ^ R_hat_0 ≤ 1 + (P₀ * g₀) / (u + 1) ↔
      (2 : ℝ) ^ R_hat_0 - 1 ≤ (P₀ * g₀) / (u + 1) := by
    constructor <;> intro h <;> linarith
  rw [h1, le_div_iff₀ hu1, ← le_div_iff₀' heps]
  constructor <;> intro h <;> linarith

/-- When `τ̂ < 0`, no power split `α ∈ [0, 1]` can satisfy `R_0 ≥ \hat R_0` (Case III). -/
theorem not_rateGBU_ge_of_tauHat_neg {P₀ P_s α g₀ g_l R_hat_0 : ℝ} (hP₀ : 0 ≤ P₀)
    (hPs : 0 ≤ P_s) (hα1 : α ≤ 1) (hg₀ : 0 ≤ g₀) (hg : 0 ≤ g_l) (hR : 0 < R_hat_0)
    (htau : tauHat P₀ g₀ R_hat_0 < 0) :
    ¬ (rateGBU P₀ P_s α g₀ g_l ≥ R_hat_0) := by
  rw [rateGBU_ge_iff_le_tauHat hP₀ hPs hα1 hg₀ hg hR]
  have hu : 0 ≤ (1 - α) * P_s * g_l := by positivity
  linarith

end Thresholds

end Papers.arxiv_2208_07155

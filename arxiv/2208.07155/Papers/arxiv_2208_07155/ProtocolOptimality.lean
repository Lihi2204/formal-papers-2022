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

public import Papers.arxiv_2208_07155.SystemModel

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CR-RSMA-SGF Optimal Power/Rate Allocation and GBU OMA Equivalence (`arXiv:2208.07155v1`)

This module formalizes Section II-B of Hongwu Liu, Kyeong Jin Kim, Theodoros A. Tsiftsis, Bruno
Clerckx, Kyung Sup Kwak, and H. Vincent Poor, *"Cognitive Radio-Inspired Rate-Splitting Multiple
Access for Semi-Grant-Free Transmissions"* (`arXiv:2208.07155v1`).

## Main declarations
* `optAlphaCaseII`, `optBetaCaseII` — optimal power allocation `α*(K)` and target rate allocation
  `β*` in Case II.
* `rateCaseI`, `rateCaseII1`, `rateCaseII2`, `rateCaseII`, `rateCaseIII`, `admittedRateRSMA` —
  achievable GFU rates across Cases I, II, and III.
* `rateCaseI_optimal`, `rateCaseII_optimal` — global constrained optimality among all GFUs and
  power splits `α ∈ [0, 1]`.
* `rateCaseII1_ge_iff`, `rateCaseI_lt_iff`, `rateCaseII_lt_iff`, `rateCaseIII_lt_iff` —
  error-propagation avoidance equivalence and exact channel-gain outage equivalences.
* `rateNOMACaseII`, `rateNOMACaseII_lt_rateCaseII` — strict achievable-rate dominance of
  CR-RSMA-SGF over CR-NOMA-SGF in Case II.
* `protocolGBURate`, `protocolGBURate_ge_iff_oma` — exact preservation of GBU OMA outage
  performance under the CR-RSMA-SGF admission protocol.

## Source correspondence
* `SGF_NOMA_RS_v4.2_-_Arxiv.tex` §II-B (Cases I–III, Remarks 2–3). In Remark 3, GBU OMA
  equivalence holds even at the threshold boundary `τ̂ = 0`, so no boundary exclusion is required.
-/

public section

noncomputable section

open Real

namespace Papers.arxiv_2208_07155

section Definitions

/-- Optimal power allocation factor `α* = 1 - τ̂ / (P_s |h_ℓ|^2)` in Case II. -/
def optAlphaCaseII (P₀ P_s g₀ g R_hat_0 : ℝ) : ℝ :=
  1 - tauHat P₀ g₀ R_hat_0 / (P_s * g)

/-- Optimal target rate allocation factor `β* = 1 - log_2(1 + τ̂) / \hat R_s` in Case II. -/
def optBetaCaseII (P₀ g₀ R_hat_0 R_hat_s : ℝ) : ℝ :=
  1 - Real.logb 2 (1 + tauHat P₀ g₀ R_hat_0) / R_hat_s

/-- Case I achievable rate `R_K^{(I)} = log_2(1 + P_s |h_K|^2)` (`α* = 0, β* = 0`). -/
def rateCaseI (P_s g_K : ℝ) : ℝ :=
  Real.logb 2 (1 + P_s * g_K)

/-- Case II first-stream achievable rate `R_{K,1}^{(II)}`. -/
def rateCaseII1 (P₀ P_s g₀ g_K R_hat_0 : ℝ) : ℝ :=
  Real.logb 2 (1 + (P_s * g_K - tauHat P₀ g₀ R_hat_0) /
    (P₀ * g₀ + tauHat P₀ g₀ R_hat_0 + 1))

/-- Case II second-stream achievable rate `R_{K,2}^{(II)} = log_2(1 + τ̂)`. -/
def rateCaseII2 (P₀ g₀ R_hat_0 : ℝ) : ℝ :=
  Real.logb 2 (1 + tauHat P₀ g₀ R_hat_0)

/-- Case II total achievable rate `R_K^{(II)} = R_{K,1}^{(II)} + R_{K,2}^{(II)}`. -/
def rateCaseII (P₀ P_s g₀ g_K R_hat_0 : ℝ) : ℝ :=
  rateCaseII1 P₀ P_s g₀ g_K R_hat_0 + rateCaseII2 P₀ g₀ R_hat_0

/-- Case III achievable rate `R_K^{(III)} = log_2(1 + P_s |h_K|^2 / (P_0 |h_0|^2 + 1))`
(`α* = 1, β* = 1`). -/
def rateCaseIII (P₀ P_s g₀ g_K : ℝ) : ℝ :=
  Real.logb 2 (1 + (P_s * g_K) / (P₀ * g₀ + 1))

/-- Admitted GFU achievable rate `R_K` across Cases I, II, and III of CR-RSMA-SGF. -/
def admittedRateRSMA (P₀ P_s g₀ g_K R_hat_0 : ℝ) : ℝ :=
  if P_s * g_K ≤ interferenceThreshold P₀ g₀ R_hat_0 then
    rateCaseI P_s g_K
  else if 0 < interferenceThreshold P₀ g₀ R_hat_0 then
    rateCaseII P₀ P_s g₀ g_K R_hat_0
  else
    rateCaseIII P₀ P_s g₀ g_K

/-- Achievable GFU rate `R_{NOMA}^{(II)}` of CR-NOMA-SGF in Case II. -/
def rateNOMACaseII (P₀ P_s g₀ g_low g_K R_hat_0 : ℝ) : ℝ :=
  if tauHat P₀ g₀ R_hat_0 < P_s * g_low then
    rateCaseIII P₀ P_s g₀ g_K
  else
    max (rateCaseI P_s g_low) (rateCaseIII P₀ P_s g₀ g_K)

/-- Achieved GBU rate under the CR-RSMA-SGF admission protocol:
- Case I (`P_s |h_K|^2 ≤ τ`): `U_K` transmits with `α* = 0`, giving `R_0(0)`;
- Case II (`0 < τ < P_s |h_K|^2`): if `R_K^{(II)} ≥ \hat R_s`, `U_K` transmits with `α*(K)`;
  otherwise `U_K` keeps silence and `U_0` transmits alone at OMA rate `log_2(1 + P_0 |h_0|^2)`;
- Case III (`τ = 0`): `U_K` transmits with `α* = 1`, giving `R_0(1)`. -/
def protocolGBURate (P₀ P_s g₀ g_K R_hat_0 R_hat_s : ℝ) : ℝ :=
  if P_s * g_K ≤ interferenceThreshold P₀ g₀ R_hat_0 then
    rateGBU P₀ P_s 0 g₀ g_K
  else if 0 < interferenceThreshold P₀ g₀ R_hat_0 then
    if rateCaseII P₀ P_s g₀ g_K R_hat_0 ≥ R_hat_s then
      rateGBU P₀ P_s (optAlphaCaseII P₀ P_s g₀ g_K R_hat_0) g₀ g_K
    else
      Real.logb 2 (1 + P₀ * g₀)
  else
    rateGBU P₀ P_s 1 g₀ g_K

theorem optAlphaCaseII_def (P₀ P_s g₀ g R_hat_0 : ℝ) :
    optAlphaCaseII P₀ P_s g₀ g R_hat_0 = 1 - tauHat P₀ g₀ R_hat_0 / (P_s * g) := (rfl)

theorem optBetaCaseII_def (P₀ g₀ R_hat_0 R_hat_s : ℝ) :
    optBetaCaseII P₀ g₀ R_hat_0 R_hat_s =
      1 - Real.logb 2 (1 + tauHat P₀ g₀ R_hat_0) / R_hat_s := (rfl)

theorem rateCaseI_def (P_s g_K : ℝ) :
    rateCaseI P_s g_K = Real.logb 2 (1 + P_s * g_K) := (rfl)

theorem rateCaseII1_def (P₀ P_s g₀ g_K R_hat_0 : ℝ) :
    rateCaseII1 P₀ P_s g₀ g_K R_hat_0 =
      Real.logb 2 (1 + (P_s * g_K - tauHat P₀ g₀ R_hat_0) /
        (P₀ * g₀ + tauHat P₀ g₀ R_hat_0 + 1)) := (rfl)

theorem rateCaseII2_def (P₀ g₀ R_hat_0 : ℝ) :
    rateCaseII2 P₀ g₀ R_hat_0 = Real.logb 2 (1 + tauHat P₀ g₀ R_hat_0) := (rfl)

theorem rateCaseII_def (P₀ P_s g₀ g_K R_hat_0 : ℝ) :
    rateCaseII P₀ P_s g₀ g_K R_hat_0 =
      rateCaseII1 P₀ P_s g₀ g_K R_hat_0 + rateCaseII2 P₀ g₀ R_hat_0 := (rfl)

theorem rateCaseIII_def (P₀ P_s g₀ g_K : ℝ) :
    rateCaseIII P₀ P_s g₀ g_K = Real.logb 2 (1 + (P_s * g_K) / (P₀ * g₀ + 1)) := (rfl)

theorem admittedRateRSMA_def (P₀ P_s g₀ g_K R_hat_0 : ℝ) :
    admittedRateRSMA P₀ P_s g₀ g_K R_hat_0 =
      if P_s * g_K ≤ interferenceThreshold P₀ g₀ R_hat_0 then rateCaseI P_s g_K
      else if 0 < interferenceThreshold P₀ g₀ R_hat_0 then rateCaseII P₀ P_s g₀ g_K R_hat_0
      else rateCaseIII P₀ P_s g₀ g_K := (rfl)

theorem rateNOMACaseII_def (P₀ P_s g₀ g_low g_K R_hat_0 : ℝ) :
    rateNOMACaseII P₀ P_s g₀ g_low g_K R_hat_0 =
      if tauHat P₀ g₀ R_hat_0 < P_s * g_low then
        rateCaseIII P₀ P_s g₀ g_K
      else
        max (rateCaseI P_s g_low) (rateCaseIII P₀ P_s g₀ g_K) := (rfl)

theorem protocolGBURate_def (P₀ P_s g₀ g_K R_hat_0 R_hat_s : ℝ) :
    protocolGBURate P₀ P_s g₀ g_K R_hat_0 R_hat_s =
      if P_s * g_K ≤ interferenceThreshold P₀ g₀ R_hat_0 then
        rateGBU P₀ P_s 0 g₀ g_K
      else if 0 < interferenceThreshold P₀ g₀ R_hat_0 then
        if rateCaseII P₀ P_s g₀ g_K R_hat_0 ≥ R_hat_s then
          rateGBU P₀ P_s (optAlphaCaseII P₀ P_s g₀ g_K R_hat_0) g₀ g_K
        else
          Real.logb 2 (1 + P₀ * g₀)
      else
        rateGBU P₀ P_s 1 g₀ g_K := (rfl)

end Definitions

section OptimalityAndEquivalences

private lemma logb2_ge_iff {x R : ℝ} (hx : 0 < x) :
    Real.logb 2 x ≥ R ↔ (2 : ℝ) ^ R ≤ x := by
  rw [ge_iff_le, Real.le_logb_iff_rpow_le (by norm_num) hx]

private lemma logb2_lt_iff {x R : ℝ} (hx : 0 < x) :
    Real.logb 2 x < R ↔ x < (2 : ℝ) ^ R :=
  Real.logb_lt_iff_lt_rpow (b := 2) (x := x) (y := R) (by norm_num) hx

private lemma logb2_le_logb2 {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.logb 2 x ≤ Real.logb 2 y :=
  (Real.logb_le_logb (b := 2) (by norm_num) hx (hx.trans_le hxy)).mpr hxy

private lemma rateGFU_monotone_in_u {y x u₁ u₂ : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ x)
    (hu₁ : 0 ≤ u₁) (hu₁₂ : u₁ ≤ u₂) :
    ((y + x + 1) * (1 + u₁)) / (y + u₁ + 1) ≤
      ((y + x + 1) * (1 + u₂)) / (y + u₂ + 1) := by
  have hd1 : 0 < y + u₁ + 1 := by linarith
  have hd2 : 0 < y + u₂ + 1 := by linarith
  rw [div_le_div_iff₀ hd1 hd2]
  have hdiff : ((y + x + 1) * (1 + u₂)) * (y + u₁ + 1) -
      ((y + x + 1) * (1 + u₁)) * (y + u₂ + 1) =
      (y + x + 1) * y * (u₂ - u₁) := by
    ring
  have hxy : 0 ≤ y + x + 1 := by linarith
  have hdu : 0 ≤ u₂ - u₁ := sub_nonneg.mpr hu₁₂
  have hpos : 0 ≤ (y + x + 1) * y * (u₂ - u₁) := by positivity
  linarith

/-- In Case I, setting `α* = 0` gives `rateGFU = rateCaseI`. -/
theorem rateGFU_zero_eq_rateCaseI (P₀ P_s g₀ g_K : ℝ) :
    rateGFU P₀ P_s 0 g₀ g_K = rateCaseI P_s g_K := by
  rw [rateGFU_def, rateGFU1_def, rateGFU2_def, sinrGFU1_def, sinrGFU2_def, rateCaseI_def]
  simp

/-- In Case III, setting `α* = 1` gives `rateGFU = rateCaseIII`. -/
theorem rateGFU_one_eq_rateCaseIII (P₀ P_s g₀ g_K : ℝ) :
    rateGFU P₀ P_s 1 g₀ g_K = rateCaseIII P₀ P_s g₀ g_K := by
  rw [rateGFU_def, rateGFU1_def, rateGFU2_def, sinrGFU1_def, sinrGFU2_def, rateCaseIII_def]
  simp

/-- Global optimality in Case I: among all GFUs `U_ℓ` (`|h_ℓ|^2 ≤ |h_K|^2`) and all power
allocations `α ∈ [0, 1]`, the GFU rate `R_ℓ(α)` is bounded above by `R_K^{(I)}`, which is
attained at `ℓ = K` and `α* = 0`. -/
theorem rateCaseI_optimal {P₀ P_s α g₀ g_l g_K : ℝ} (hP₀ : 0 ≤ P₀) (hPs : 0 ≤ P_s)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hg₀ : 0 ≤ g₀) (hg_l : 0 ≤ g_l) (hg_lK : g_l ≤ g_K) :
    rateGFU P₀ P_s α g₀ g_l ≤ rateCaseI P_s g_K := by
  rw [rateGFU_eq_logb hP₀ hPs hα0 hα1 hg₀ hg_l, rateCaseI_def]
  have hu0 : 0 ≤ (1 - α) * P_s * g_l := by positivity
  have hPg : 0 ≤ P_s * g_l := by positivity
  have hux : (1 - α) * P_s * g_l ≤ P_s * g_l := by
    have : (1 - α) * (P_s * g_l) ≤ 1 * (P_s * g_l) :=
      mul_le_mul_of_nonneg_right (by linarith) hPg
    linarith
  have hy : 0 ≤ P₀ * g₀ := by positivity
  have hmono := rateGFU_monotone_in_u hy hPg hu0 hux
  have hd : 0 < P₀ * g₀ + P_s * g_l + 1 := by positivity
  have heq : ((P₀ * g₀ + P_s * g_l + 1) * (1 + P_s * g_l)) /
      (P₀ * g₀ + P_s * g_l + 1) = 1 + P_s * g_l := by
    field_simp [hd.ne']
  rw [heq] at hmono
  have harg : 0 < ((P₀ * g₀ + P_s * g_l + 1) * (1 + (1 - α) * P_s * g_l)) /
      (P₀ * g₀ + (1 - α) * P_s * g_l + 1) := by positivity
  refine logb2_le_logb2 harg ?_
  have hleK : P_s * g_l ≤ P_s * g_K := mul_le_mul_of_nonneg_left hg_lK hPs
  linarith

/-- In Case II (`0 < τ̂ < P_s g`), the optimal power split `α*` lies strictly in `(0, 1)`. -/
theorem optAlphaCaseII_mem_Ioo {P₀ P_s g₀ g R_hat_0 : ℝ}
    (htau : 0 < tauHat P₀ g₀ R_hat_0) (hgt : tauHat P₀ g₀ R_hat_0 < P_s * g) :
    0 < optAlphaCaseII P₀ P_s g₀ g R_hat_0 ∧ optAlphaCaseII P₀ P_s g₀ g R_hat_0 < 1 := by
  rw [optAlphaCaseII_def]
  have hPg : 0 < P_s * g := htau.trans hgt
  constructor
  · rw [sub_pos, div_lt_one hPg]
    exact hgt
  · rw [sub_lt_self_iff]
    exact div_pos htau hPg

/-- In Case II, setting `α = α*(K)` makes the GBU achieve its exact target rate `\hat R_0`. -/
theorem rateGBU_optAlphaCaseII_eq {P₀ P_s g₀ g_K R_hat_0 : ℝ}
    (hR : 0 < R_hat_0) (htau : 0 < tauHat P₀ g₀ R_hat_0) (hgt : tauHat P₀ g₀ R_hat_0 < P_s * g_K) :
    rateGBU P₀ P_s (optAlphaCaseII P₀ P_s g₀ g_K R_hat_0) g₀ g_K = R_hat_0 := by
  have hPg : (P_s * g_K) ≠ 0 := (htau.trans hgt).ne'
  rw [rateGBU_def, sinrGBU_def, optAlphaCaseII_def]
  have hu : (1 - (1 - tauHat P₀ g₀ R_hat_0 / (P_s * g_K))) * P_s * g_K =
      tauHat P₀ g₀ R_hat_0 := by
    calc
      (1 - (1 - tauHat P₀ g₀ R_hat_0 / (P_s * g_K))) * P_s * g_K =
          (tauHat P₀ g₀ R_hat_0 / (P_s * g_K)) * (P_s * g_K) := by ring
      _ = tauHat P₀ g₀ R_hat_0 := div_mul_cancel₀ _ hPg
  rw [hu, tauHat_def, epsilon₀_def]
  have heps : 0 < (2 : ℝ) ^ R_hat_0 - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hR)
  have hP₀g₀ : 0 < (P₀ * g₀) / ((2 : ℝ) ^ R_hat_0 - 1) := by
    rw [tauHat_def, epsilon₀_def] at htau
    linarith
  have hdiv : (P₀ * g₀) / ((2 : ℝ) ^ R_hat_0 - 1) ≠ 0 := hP₀g₀.ne'
  have hsimp : 1 + (P₀ * g₀) / ((P₀ * g₀) / ((2 : ℝ) ^ R_hat_0 - 1) - 1 + 1) =
      (2 : ℝ) ^ R_hat_0 := by
    have hsub : (P₀ * g₀) / ((2 : ℝ) ^ R_hat_0 - 1) - 1 + 1 =
        (P₀ * g₀) / ((2 : ℝ) ^ R_hat_0 - 1) := by ring
    rw [hsub, div_div_eq_mul_div, mul_comm (P₀ * g₀) ((2 : ℝ) ^ R_hat_0 - 1)]
    have hPg₀_ne : P₀ * g₀ ≠ 0 := left_ne_zero_of_mul hdiv
    rw [mul_div_cancel_right₀ _ hPg₀_ne]
    ring
  rw [hsimp, Real.logb_rpow (by norm_num) (by norm_num)]

/-- In Case II, `R_K^{(II)}` equals `rateGFU` evaluated at the optimal power split `α*(K)`. -/
theorem rateCaseII_eq_rateGFU {P₀ P_s g₀ g_K R_hat_0 : ℝ}
    (htau : 0 < tauHat P₀ g₀ R_hat_0) (hgt : tauHat P₀ g₀ R_hat_0 < P_s * g_K) :
    rateCaseII P₀ P_s g₀ g_K R_hat_0 =
      rateGFU P₀ P_s (optAlphaCaseII P₀ P_s g₀ g_K R_hat_0) g₀ g_K := by
  have hPg : (P_s * g_K) ≠ 0 := (htau.trans hgt).ne'
  rw [rateCaseII_def, rateCaseII1_def, rateCaseII2_def, rateGFU_def, rateGFU1_def, rateGFU2_def,
    sinrGFU1_def, sinrGFU2_def, optAlphaCaseII_def]
  have hu : (1 - (1 - tauHat P₀ g₀ R_hat_0 / (P_s * g_K))) * P_s * g_K =
      tauHat P₀ g₀ R_hat_0 := by
    calc
      (1 - (1 - tauHat P₀ g₀ R_hat_0 / (P_s * g_K))) * P_s * g_K =
          (tauHat P₀ g₀ R_hat_0 / (P_s * g_K)) * (P_s * g_K) := by ring
      _ = tauHat P₀ g₀ R_hat_0 := div_mul_cancel₀ _ hPg
  have hnum : (1 - tauHat P₀ g₀ R_hat_0 / (P_s * g_K)) * P_s * g_K =
      P_s * g_K - tauHat P₀ g₀ R_hat_0 := by
    calc
      (1 - tauHat P₀ g₀ R_hat_0 / (P_s * g_K)) * P_s * g_K =
          P_s * g_K - (tauHat P₀ g₀ R_hat_0 / (P_s * g_K)) * (P_s * g_K) := by ring
      _ = P_s * g_K - tauHat P₀ g₀ R_hat_0 := by rw [div_mul_cancel₀ _ hPg]
  rw [hu, hnum]

/-- Closed-form single-logarithm expression for `R_K^{(II)}`. -/
theorem rateCaseII_eq_logb {P₀ P_s g₀ g_K R_hat_0 : ℝ} (hP₀ : 0 ≤ P₀) (hg₀ : 0 ≤ g₀)
    (htau : 0 < tauHat P₀ g₀ R_hat_0) (hgt : tauHat P₀ g₀ R_hat_0 < P_s * g_K) :
    rateCaseII P₀ P_s g₀ g_K R_hat_0 =
      Real.logb 2 (((P₀ * g₀ + P_s * g_K + 1) * (1 + tauHat P₀ g₀ R_hat_0)) /
        (P₀ * g₀ + tauHat P₀ g₀ R_hat_0 + 1)) := by
  rw [rateCaseII_def, rateCaseII1_def, rateCaseII2_def]
  have hPg₀ : 0 ≤ P₀ * g₀ := by positivity
  have hd : 0 < P₀ * g₀ + tauHat P₀ g₀ R_hat_0 + 1 := by linarith
  have h1 : 0 < 1 + (P_s * g_K - tauHat P₀ g₀ R_hat_0) /
      (P₀ * g₀ + tauHat P₀ g₀ R_hat_0 + 1) := by
    have : 0 < P_s * g_K - tauHat P₀ g₀ R_hat_0 := sub_pos.mpr hgt
    positivity
  have h2 : 0 < 1 + tauHat P₀ g₀ R_hat_0 := by linarith
  rw [← Real.logb_mul h1.ne' h2.ne']
  congr 1
  have hdne := hd.ne'
  field_simp [hdne]
  ring

/-- Global constrained optimality in Case II: among all GFUs `U_ℓ` (`|h_ℓ|^2 ≤ |h_K|^2`) and all
power allocations `α ∈ [0, 1]` preserving the GBU QoS constraint `R_0(α) ≥ \hat R_0`, the
achievable GFU rate `R_ℓ(α)` is bounded above by `R_K^{(II)}`, attained at `ℓ = K` and
`α*(K)`. -/
theorem rateCaseII_optimal {P₀ P_s α g₀ g_l g_K R_hat_0 : ℝ} (hP₀ : 0 ≤ P₀)
    (hPs : 0 < P_s) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hg₀ : 0 ≤ g₀) (hg_l : 0 ≤ g_l)
    (hg_lK : g_l ≤ g_K) (hR : 0 < R_hat_0) (htau : 0 < tauHat P₀ g₀ R_hat_0)
    (hgt : tauHat P₀ g₀ R_hat_0 < P_s * g_K)
    (hgbu : rateGBU P₀ P_s α g₀ g_l ≥ R_hat_0) :
    rateGFU P₀ P_s α g₀ g_l ≤ rateCaseII P₀ P_s g₀ g_K R_hat_0 := by
  have hu_le : (1 - α) * P_s * g_l ≤ tauHat P₀ g₀ R_hat_0 :=
    (rateGBU_ge_iff_le_tauHat hP₀ hPs.le hα1 hg₀ hg_l hR).mp hgbu
  have hu0 : 0 ≤ (1 - α) * P_s * g_l := by positivity
  have hPg : 0 ≤ P_s * g_l := by positivity
  have hy : 0 ≤ P₀ * g₀ := by positivity
  rw [rateGFU_eq_logb hP₀ hPs.le hα0 hα1 hg₀ hg_l,
    rateCaseII_eq_logb hP₀ hg₀ htau hgt]
  have hmono1 := rateGFU_monotone_in_u hy hPg hu0 hu_le
  have hd : 0 < P₀ * g₀ + tauHat P₀ g₀ R_hat_0 + 1 := by linarith
  have h1tau : 0 ≤ 1 + tauHat P₀ g₀ R_hat_0 := by linarith
  have hPg_le : P_s * g_l ≤ P_s * g_K := mul_le_mul_of_nonneg_left hg_lK hPs.le
  have hmono2 : ((P₀ * g₀ + P_s * g_l + 1) * (1 + tauHat P₀ g₀ R_hat_0)) /
      (P₀ * g₀ + tauHat P₀ g₀ R_hat_0 + 1) ≤
      ((P₀ * g₀ + P_s * g_K + 1) * (1 + tauHat P₀ g₀ R_hat_0)) /
      (P₀ * g₀ + tauHat P₀ g₀ R_hat_0 + 1) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) h1tau) hd.le
  have harg : 0 < ((P₀ * g₀ + P_s * g_l + 1) * (1 + (1 - α) * P_s * g_l)) /
      (P₀ * g₀ + (1 - α) * P_s * g_l + 1) := by positivity
  exact logb2_le_logb2 harg (hmono1.trans hmono2)

/-- Error-propagation avoidance equivalence in Case II: with `β*` chosen as `optBetaCaseII`,
decoding `x_{K,1}` without outage (`R_{K,1}^{(II)} ≥ β* \hat R_s`) is equivalent to total rate
non-outage `R_K^{(II)} ≥ \hat R_s`. -/
theorem rateCaseII1_ge_iff {P₀ P_s g₀ g_K R_hat_0 R_hat_s : ℝ} (hRs : R_hat_s ≠ 0) :
    rateCaseII1 P₀ P_s g₀ g_K R_hat_0 ≥
      optBetaCaseII P₀ g₀ R_hat_0 R_hat_s * R_hat_s ↔
      rateCaseII P₀ P_s g₀ g_K R_hat_0 ≥ R_hat_s := by
  rw [optBetaCaseII_def, rateCaseII_def, rateCaseII2_def]
  have hmul : (1 - Real.logb 2 (1 + tauHat P₀ g₀ R_hat_0) / R_hat_s) * R_hat_s =
      R_hat_s - Real.logb 2 (1 + tauHat P₀ g₀ R_hat_0) := by
    field_simp [hRs]
  rw [hmul]
  constructor <;> intro h <;> linarith

/-- Channel-gain characterization of Case I outage (`R_K^{(I)} < \hat R_s`). -/
theorem rateCaseI_lt_iff {P_s g_K R_hat_s : ℝ} (hPs : 0 < P_s) (hgK : 0 ≤ g_K) :
    rateCaseI P_s g_K < R_hat_s ↔ g_K < etaS P_s R_hat_s := by
  rw [rateCaseI_def, etaS_def, epsilonS_def]
  have harg : 0 < 1 + P_s * g_K := by positivity
  rw [logb2_lt_iff harg, lt_div_iff₀' hPs]
  constructor <;> intro h <;> linarith

/-- Channel-gain characterization of Case II outage (`R_K^{(II)} < \hat R_s`). -/
theorem rateCaseII_lt_iff {P₀ P_s g₀ g_K R_hat_0 R_hat_s : ℝ} (hP₀ : 0 ≤ P₀)
    (hPs : 0 < P_s) (hg₀ : 0 ≤ g₀) (hR₀ : 0 < R_hat_0)
    (htau : 0 < tauHat P₀ g₀ R_hat_0) (hgt : tauHat P₀ g₀ R_hat_0 < P_s * g_K) :
    rateCaseII P₀ P_s g₀ g_K R_hat_0 < R_hat_s ↔
      g_K < ((1 + epsilonS R_hat_s) * (1 + epsilon₀ R_hat_0) - (1 + P₀ * g₀)) / P_s := by
  rw [rateCaseII_eq_logb hP₀ hg₀ htau hgt]
  have hPg₀_nn : 0 ≤ P₀ * g₀ := by positivity
  have hd : 0 < P₀ * g₀ + tauHat P₀ g₀ R_hat_0 + 1 := by linarith
  have h1tau : 0 < 1 + tauHat P₀ g₀ R_hat_0 := by linarith
  have hnum_pos : 0 < P₀ * g₀ + P_s * g_K + 1 := by linarith
  have harg : 0 < ((P₀ * g₀ + P_s * g_K + 1) * (1 + tauHat P₀ g₀ R_hat_0)) /
      (P₀ * g₀ + tauHat P₀ g₀ R_hat_0 + 1) := by positivity
  rw [logb2_lt_iff harg, div_lt_iff₀ hd]
  have heps : 0 < epsilon₀ R_hat_0 := epsilon₀_pos hR₀
  have heps_ne := heps.ne'
  have htau_eq : 1 + tauHat P₀ g₀ R_hat_0 = (P₀ * g₀) / epsilon₀ R_hat_0 := by
    rw [tauHat_def]
    ring
  have hden_eq : P₀ * g₀ + tauHat P₀ g₀ R_hat_0 + 1 =
      (P₀ * g₀) * (1 + epsilon₀ R_hat_0) / epsilon₀ R_hat_0 := by
    rw [tauHat_def]
    field_simp [heps_ne]
    ring
  have hPg₀ : 0 < P₀ * g₀ := by
    have : 0 < (P₀ * g₀) / epsilon₀ R_hat_0 := by linarith
    exact (div_pos_iff_of_pos_right heps).mp this
  rw [htau_eq, hden_eq]
  have hrewrite : (2 : ℝ) ^ R_hat_s * ((P₀ * g₀) * (1 + epsilon₀ R_hat_0) / epsilon₀ R_hat_0) =
      ((1 + epsilonS R_hat_s) * (1 + epsilon₀ R_hat_0)) * ((P₀ * g₀) / epsilon₀ R_hat_0) := by
    rw [epsilonS_def]
    ring
  have hpos_fac : 0 < (P₀ * g₀) / epsilon₀ R_hat_0 := div_pos hPg₀ heps
  rw [hrewrite, mul_lt_mul_iff_left₀ hpos_fac, lt_div_iff₀' hPs]
  constructor <;> intro h <;> linarith

/-- Channel-gain characterization of Case III outage (`R_K^{(III)} < \hat R_s`). -/
theorem rateCaseIII_lt_iff {P₀ P_s g₀ g_K R_hat_s : ℝ} (hP₀ : 0 ≤ P₀) (hPs : 0 < P_s)
    (hg₀ : 0 ≤ g₀) (hgK : 0 ≤ g_K) :
    rateCaseIII P₀ P_s g₀ g_K < R_hat_s ↔
      g_K < etaS P_s R_hat_s * (P₀ * g₀ + 1) := by
  rw [rateCaseIII_def, etaS_def, epsilonS_def]
  have hd : 0 < P₀ * g₀ + 1 := by positivity
  have harg : 0 < 1 + (P_s * g_K) / (P₀ * g₀ + 1) := by positivity
  rw [logb2_lt_iff harg]
  have h1 : 1 + (P_s * g_K) / (P₀ * g₀ + 1) < (2 : ℝ) ^ R_hat_s ↔
      (P_s * g_K) / (P₀ * g₀ + 1) < (2 : ℝ) ^ R_hat_s - 1 := by
    constructor <;> intro h <;> linarith
  rw [h1, div_lt_iff₀ hd, ← lt_div_iff₀' hPs, div_mul_eq_mul_div]

/-- Strict dominance over Case III NOMA rate when `τ̂ > 0`: `R_K^{(III)} < R_K^{(II)}`. -/
theorem rateCaseIII_lt_rateCaseII {P₀ P_s g₀ g_K R_hat_0 : ℝ} (hP₀ : 0 < P₀)
    (hg₀ : 0 < g₀) (htau : 0 < tauHat P₀ g₀ R_hat_0)
    (hgt : tauHat P₀ g₀ R_hat_0 < P_s * g_K) :
    rateCaseIII P₀ P_s g₀ g_K < rateCaseII P₀ P_s g₀ g_K R_hat_0 := by
  rw [rateCaseIII_def, rateCaseII_eq_logb hP₀.le hg₀.le htau hgt]
  have hy : 0 < P₀ * g₀ := mul_pos hP₀ hg₀
  have hPgK : 0 < P_s * g_K := htau.trans hgt
  have h1 : 0 < 1 + (P_s * g_K) / (P₀ * g₀ + 1) := by positivity
  have hd1 : 0 < P₀ * g₀ + 1 := by linarith
  have hd2 : 0 < P₀ * g₀ + tauHat P₀ g₀ R_hat_0 + 1 := by linarith
  have hnum : 0 < P₀ * g₀ + P_s * g_K + 1 := by linarith
  have htau1 : 0 < 1 + tauHat P₀ g₀ R_hat_0 := by linarith
  refine (Real.logb_lt_logb_iff (by norm_num) h1 (by positivity)).mpr ?_
  have heq : 1 + (P_s * g_K) / (P₀ * g₀ + 1) =
      (P₀ * g₀ + P_s * g_K + 1) / (P₀ * g₀ + 1) := by
    field_simp [hd1.ne']
    ring
  rw [heq, div_lt_div_iff₀ hd1 hd2]
  have hprod : (P₀ * g₀ + 1) * (1 + tauHat P₀ g₀ R_hat_0) -
      (P₀ * g₀ + tauHat P₀ g₀ R_hat_0 + 1) = (P₀ * g₀) * tauHat P₀ g₀ R_hat_0 := by
    ring
  have hpos : 0 < (P₀ * g₀) * tauHat P₀ g₀ R_hat_0 := mul_pos hy htau
  have hsub : P₀ * g₀ + tauHat P₀ g₀ R_hat_0 + 1 <
      (P₀ * g₀ + 1) * (1 + tauHat P₀ g₀ R_hat_0) := by linarith
  calc
    (P₀ * g₀ + P_s * g_K + 1) * (P₀ * g₀ + tauHat P₀ g₀ R_hat_0 + 1) <
        (P₀ * g₀ + P_s * g_K + 1) * ((P₀ * g₀ + 1) * (1 + tauHat P₀ g₀ R_hat_0)) :=
      mul_lt_mul_of_pos_left hsub hnum
    _ = (P₀ * g₀ + P_s * g_K + 1) * (1 + tauHat P₀ g₀ R_hat_0) * (P₀ * g₀ + 1) := by ring

/-- Strict dominance over Case I NOMA fallback rate when `P_s |h_k|^2 ≤ τ̂ < P_s |h_K|^2`:
`R_k^{(I)} < R_K^{(II)}`. -/
theorem rateCaseI_lt_rateCaseII {P₀ P_s g₀ g_low g_K R_hat_0 : ℝ} (hP₀ : 0 ≤ P₀)
    (hPs : 0 < P_s) (hg₀ : 0 ≤ g₀) (htau : 0 < tauHat P₀ g₀ R_hat_0)
    (hle : P_s * g_low ≤ tauHat P₀ g₀ R_hat_0) (hgt : tauHat P₀ g₀ R_hat_0 < P_s * g_K)
    (hg_low : 0 ≤ g_low) :
    rateCaseI P_s g_low < rateCaseII P₀ P_s g₀ g_K R_hat_0 := by
  have hPg_low : 0 ≤ P_s * g_low := by positivity
  rw [rateCaseI_def, rateCaseII_def, rateCaseII1_def, rateCaseII2_def]
  have hI_le : Real.logb 2 (1 + P_s * g_low) ≤ Real.logb 2 (1 + tauHat P₀ g₀ R_hat_0) := by
    have h1 : 0 < 1 + P_s * g_low := by positivity
    refine logb2_le_logb2 h1 (by linarith)
  have hII1_pos : 0 < Real.logb 2 (1 + (P_s * g_K - tauHat P₀ g₀ R_hat_0) /
      (P₀ * g₀ + tauHat P₀ g₀ R_hat_0 + 1)) := by
    refine Real.logb_pos (by norm_num) ?_
    have hPg₀ : 0 ≤ P₀ * g₀ := by positivity
    have hd : 0 < P₀ * g₀ + tauHat P₀ g₀ R_hat_0 + 1 := by linarith
    have hn : 0 < P_s * g_K - tauHat P₀ g₀ R_hat_0 := sub_pos.mpr hgt
    linarith [div_pos hn hd]
  linarith

/-- In Case II, CR-RSMA-SGF strictly outperforms CR-NOMA-SGF (`R_K^{(II)} > R_{NOMA}^{(II)}`)
both when `0 < τ < P_s |h_1|^2` and when `P_s |h_k|^2 ≤ τ < P_s |h_{k+1}|^2`. -/
theorem rateNOMACaseII_lt_rateCaseII {P₀ P_s g₀ g_low g_K R_hat_0 : ℝ} (hP₀ : 0 < P₀)
    (hPs : 0 < P_s) (hg₀ : 0 < g₀) (hg_low : 0 ≤ g_low)
    (htau : 0 < tauHat P₀ g₀ R_hat_0) (hgt : tauHat P₀ g₀ R_hat_0 < P_s * g_K) :
    rateNOMACaseII P₀ P_s g₀ g_low g_K R_hat_0 < rateCaseII P₀ P_s g₀ g_K R_hat_0 := by
  rw [rateNOMACaseII_def]
  split_ifs with h
  · exact rateCaseIII_lt_rateCaseII hP₀ hg₀ htau hgt
  · push Not at h
    exact max_lt (rateCaseI_lt_rateCaseII hP₀.le hPs hg₀.le htau h hgt hg_low)
      (rateCaseIII_lt_rateCaseII hP₀ hg₀ htau hgt)

/-- Unconditional GBU OMA outage equivalence: for all nonnegative powers and channel gains and all
`\hat R_0 > 0`, the GBU succeeds (`R_0 ≥ \hat R_0`) under CR-RSMA-SGF if and only if it succeeds
under OMA (`log_2(1 + P_0 |h_0|^2) ≥ \hat R_0`). -/
theorem protocolGBURate_ge_iff_oma {P₀ P_s g₀ g_K R_hat_0 R_hat_s : ℝ} (hP₀ : 0 ≤ P₀)
    (hPs : 0 ≤ P_s) (hg₀ : 0 ≤ g₀) (hgK : 0 ≤ g_K) (hR₀ : 0 < R_hat_0) :
    protocolGBURate P₀ P_s g₀ g_K R_hat_0 R_hat_s ≥ R_hat_0 ↔
      Real.logb 2 (1 + P₀ * g₀) ≥ R_hat_0 := by
  have heps : 0 < epsilon₀ R_hat_0 := epsilon₀_pos hR₀
  have harg_oma : 0 < 1 + P₀ * g₀ := by positivity
  have homa_iff : Real.logb 2 (1 + P₀ * g₀) ≥ R_hat_0 ↔ 0 ≤ tauHat P₀ g₀ R_hat_0 := by
    rw [logb2_ge_iff harg_oma, tauHat_def]
    constructor <;> intro h
    · rw [sub_nonneg, le_div_iff₀ heps]
      rw [epsilon₀_def]
      linarith
    · rw [sub_nonneg, le_div_iff₀ heps, epsilon₀_def] at h
      linarith
  rw [homa_iff, protocolGBURate_def]
  split_ifs with hI hII hII_rate
  · rcases lt_or_ge (tauHat P₀ g₀ R_hat_0) 0 with hneg | hnonneg
    · have hnot : ¬ (rateGBU P₀ P_s 0 g₀ g_K ≥ R_hat_0) :=
        not_rateGBU_ge_of_tauHat_neg hP₀ hPs (by norm_num) hg₀ hgK hR₀ hneg
      exact ⟨fun h => (hnot h).elim, fun h => (hneg.not_ge h).elim⟩
    · have hτ : interferenceThreshold P₀ g₀ R_hat_0 = tauHat P₀ g₀ R_hat_0 := by
        rw [interferenceThreshold_def, max_eq_right hnonneg]
      rw [hτ] at hI
      have hgbu : rateGBU P₀ P_s 0 g₀ g_K ≥ R_hat_0 := by
        rw [rateGBU_ge_iff_le_tauHat hP₀ hPs (by norm_num) hg₀ hgK hR₀]
        simpa using hI
      exact ⟨fun _ => hnonneg, fun _ => hgbu⟩
  · have hpos : 0 < tauHat P₀ g₀ R_hat_0 := by
      rcases le_or_gt (tauHat P₀ g₀ R_hat_0) 0 with hle | hpos
      · rw [interferenceThreshold_def, max_eq_left hle] at hII
        exact absurd hII (lt_irrefl 0)
      · exact hpos
    have hτ : interferenceThreshold P₀ g₀ R_hat_0 = tauHat P₀ g₀ R_hat_0 := by
      rw [interferenceThreshold_def, max_eq_right hpos.le]
    rw [hτ] at hI
    push Not at hI
    rw [rateGBU_optAlphaCaseII_eq hR₀ hpos hI]
    exact ⟨fun _ => hpos.le, fun _ => le_rfl⟩
  · have hpos : 0 < tauHat P₀ g₀ R_hat_0 := by
      rcases le_or_gt (tauHat P₀ g₀ R_hat_0) 0 with hle | hpos
      · rw [interferenceThreshold_def, max_eq_left hle] at hII
        exact absurd hII (lt_irrefl 0)
      · exact hpos
    rw [homa_iff]
  · have hnonpos : tauHat P₀ g₀ R_hat_0 ≤ 0 := by
      rcases le_or_gt (tauHat P₀ g₀ R_hat_0) 0 with hle | hpos
      · exact hle
      · have hτ : 0 < interferenceThreshold P₀ g₀ R_hat_0 := by
          rw [interferenceThreshold_def]
          exact lt_of_lt_of_le hpos (le_max_right 0 _)
        exact absurd hτ hII
    rcases lt_or_eq_of_le hnonpos with hneg | hzero
    · have hnot : ¬ (rateGBU P₀ P_s 1 g₀ g_K ≥ R_hat_0) :=
        not_rateGBU_ge_of_tauHat_neg hP₀ hPs le_rfl hg₀ hgK hR₀ hneg
      exact ⟨fun h => (hnot h).elim, fun h => (hneg.not_ge h).elim⟩
    · have hgbu : rateGBU P₀ P_s 1 g₀ g_K ≥ R_hat_0 := by
        rw [rateGBU_ge_iff_le_tauHat hP₀ hPs le_rfl hg₀ hgK hR₀, hzero]
        simp
      exact ⟨fun _ => hzero.symm.le, fun _ => hgbu⟩

/-- Channel-gain characterization of the CR-RSMA-SGF outage event `admittedRateRSMA < \hat R_s`
partitioned into Case I (`η_0 < g_0`, `g_K ≤ τ̂ / P_s`, `g_K < η_s`), Case II (`η_0 < g_0`,
`τ̂ / P_s < g_K`, `g_K < ((1 + ε_s)(1 + ε_0) - (1 + P_0 g_0)) / P_s`), and Case III
(`g_0 ≤ η_0`, `g_K < η_s (P_0 g_0 + 1)`). -/
theorem admittedRateRSMA_lt_iff {P₀ P_s g₀ g_K R_hat_0 R_hat_s : ℝ} (hP₀ : 0 < P₀)
    (hPs : 0 < P_s) (hg₀ : 0 ≤ g₀) (hgK : 0 ≤ g_K) (hR₀ : 0 < R_hat_0) :
    admittedRateRSMA P₀ P_s g₀ g_K R_hat_0 < R_hat_s ↔
      (eta₀ P₀ R_hat_0 < g₀ ∧ g_K ≤ tauHat P₀ g₀ R_hat_0 / P_s ∧ g_K < etaS P_s R_hat_s) ∨
      (eta₀ P₀ R_hat_0 < g₀ ∧ tauHat P₀ g₀ R_hat_0 / P_s < g_K ∧
        g_K < ((1 + epsilonS R_hat_s) * (1 + epsilon₀ R_hat_0) - (1 + P₀ * g₀)) / P_s) ∨
      (g₀ ≤ eta₀ P₀ R_hat_0 ∧ g_K < etaS P_s R_hat_s * (P₀ * g₀ + 1)) := by
  rw [admittedRateRSMA_def]
  have htau_pos := zero_lt_tauHat_iff (g₀ := g₀) hP₀ hR₀
  have htau_le := tauHat_nonpos_iff (g₀ := g₀) hP₀ hR₀
  split_ifs with hI hII
  · rcases le_or_gt g₀ (eta₀ P₀ R_hat_0) with hg₀_le | hg₀_gt
    · have hτ0 : interferenceThreshold P₀ g₀ R_hat_0 = 0 := by
        rw [interferenceThreshold_def, max_eq_left (htau_le.mpr hg₀_le)]
      rw [hτ0] at hI
      have hgK0 : g_K = 0 := by nlinarith
      subst hgK0
      rw [rateCaseI_def]
      simp only [mul_zero, add_zero, Real.logb_one]
      constructor
      · intro hRs
        right; right
        refine ⟨hg₀_le, ?_⟩
        have hεs : 0 < epsilonS R_hat_s := epsilonS_pos hRs
        have hηs : 0 < etaS P_s R_hat_s := etaS_pos hPs hRs
        have : 0 < P₀ * g₀ + 1 := by positivity
        positivity
      · rintro (⟨hlt, _⟩ | ⟨hlt, _⟩ | ⟨_, hpos⟩)
        · exact absurd hlt (not_lt.mpr hg₀_le)
        · exact absurd hlt (not_lt.mpr hg₀_le)
        · have heps : 0 < epsilonS R_hat_s := by
            rw [etaS_def] at hpos
            have h1 : 0 < P₀ * g₀ + 1 := by positivity
            exact (div_pos_iff_of_pos_right hPs).mp (pos_of_mul_pos_left hpos h1.le)
          rw [epsilonS_def, sub_pos] at heps
          by_contra! hle
          have : (2 : ℝ) ^ R_hat_s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hle
          linarith
    · have hτ : interferenceThreshold P₀ g₀ R_hat_0 = tauHat P₀ g₀ R_hat_0 := by
        rw [interferenceThreshold_def, max_eq_right (htau_pos.mpr hg₀_gt).le]
      rw [hτ, mul_comm P_s g_K, ← le_div_iff₀ hPs] at hI
      rw [rateCaseI_lt_iff hPs hgK]
      constructor
      · intro h
        exact Or.inl ⟨hg₀_gt, hI, h⟩
      · rintro (⟨_, _, h⟩ | ⟨_, hgt, _⟩ | ⟨hle, _⟩)
        · exact h
        · exact absurd hI (not_le.mpr hgt)
        · exact absurd hg₀_gt (not_lt.mpr hle)
  · have hτ_pos : 0 < tauHat P₀ g₀ R_hat_0 := by
      rcases le_or_gt (tauHat P₀ g₀ R_hat_0) 0 with hle | hpos
      · rw [interferenceThreshold_def, max_eq_left hle] at hII
        exact absurd hII (lt_irrefl 0)
      · exact hpos
    have hg₀_gt : eta₀ P₀ R_hat_0 < g₀ := htau_pos.mp hτ_pos
    have hτ : interferenceThreshold P₀ g₀ R_hat_0 = tauHat P₀ g₀ R_hat_0 := by
      rw [interferenceThreshold_def, max_eq_right hτ_pos.le]
    rw [hτ] at hI
    push Not at hI
    have hgK_gt : tauHat P₀ g₀ R_hat_0 / P_s < g_K := (div_lt_iff₀' hPs).mpr hI
    rw [rateCaseII_lt_iff hP₀.le hPs hg₀ hR₀ hτ_pos hI]
    constructor
    · intro h
      exact Or.inr (Or.inl ⟨hg₀_gt, hgK_gt, h⟩)
    · rintro (⟨_, hle, _⟩ | ⟨_, _, h⟩ | ⟨hle, _⟩)
      · exact absurd hgK_gt (not_lt.mpr hle)
      · exact h
      · exact absurd hg₀_gt (not_lt.mpr hle)
  · have hτ_nonpos : tauHat P₀ g₀ R_hat_0 ≤ 0 := by
      rcases le_or_gt (tauHat P₀ g₀ R_hat_0) 0 with hle | hpos
      · exact hle
      · have hτ : 0 < interferenceThreshold P₀ g₀ R_hat_0 := by
          rw [interferenceThreshold_def]
          exact lt_of_lt_of_le hpos (le_max_right 0 _)
        exact absurd hτ hII
    have hg₀_le : g₀ ≤ eta₀ P₀ R_hat_0 := htau_le.mp hτ_nonpos
    rw [rateCaseIII_lt_iff hP₀.le hPs hg₀ hgK]
    constructor
    · intro h
      exact Or.inr (Or.inr ⟨hg₀_le, h⟩)
    · rintro (⟨hlt, _⟩ | ⟨hlt, _⟩ | ⟨_, h⟩)
      · exact absurd hlt (not_lt.mpr hg₀_le)
      · exact absurd hlt (not_lt.mpr hg₀_le)
      · exact h

end OptimalityAndEquivalences

end Papers.arxiv_2208_07155

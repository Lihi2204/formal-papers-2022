module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyang Song, Zheng Shi, Qingping Dou,
   Guanghua Yang, Yunfei Li, Shaodan Ma, "Outage Probability Analysis of HARQ-Aided Terahertz
   Communications", arXiv:2209.13638 (v1), https://arxiv.org/abs/2209.13638. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.Real
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import TauCeti.Analysis.SpecialFunctions.Erf.Basic

/-!
# Terahertz Channel Model, Pointing Error, and HARQ Mutual Information

This module formalizes the system model of HARQ-aided terahertz (THz) communications from
Section II and Section III preamble of `arXiv:2209.13638v1`
(`thz-harq_202107042109.tex`):

1. **Deterministic THz path gain (`thzPathGain`)**: free-space spreading and molecular-absorption
   attenuation factor (`\eqref{eqn:path gain}`).
2. **Stochastic antenna misalignment parameters**: normalized beamwidth ratio `pointingZeta`,
   maximum collected power fraction `pointingMaxFraction`, equivalent beamwidth squared
   `equivBeamWidthSq`, and pointing-error shape parameter `pointingShapeParam`.
3. **Combined $\alpha$-$\mu$ fading and pointing-error envelope PDF and CDF**: probability density
   function `alphaMuPointingPdf` (`\eqref{eqn:PDF}`), closed-form integer-$\mu$ cumulative
   distribution function `alphaMuPointingCdf` (`\eqref{eqn:CDF}`), and general real-$\mu$ CDF
   `alphaMuPointingRealCdf`.
4. **HARQ mutual information and outage probability**: per-round SNR `instantaneousSnr`,
   combined SNR `totalChaseSnr`, accumulated mutual information `typeIMutualInfo`
   (`\eqref{eqn:harq I}`) for Type-I HARQ and `chaseCombiningMutualInfo` (`\eqref{eqn:harq cc}`)
   for HARQ with Chase combining (HARQ-CC), together with `outageProb` (`\eqref{eqn:pout}`).

## Main declarations

* `Papers.«arxiv-2209.13638».thzPathGain`, `Papers.«arxiv-2209.13638».thzPathGain_pos`
* `Papers.«arxiv-2209.13638».pointingZeta`, `Papers.«arxiv-2209.13638».pointingMaxFraction`,
  `Papers.«arxiv-2209.13638».equivBeamWidthSq`, `Papers.«arxiv-2209.13638».pointingShapeParam`
* `Papers.«arxiv-2209.13638».alphaMuPointingPdf`, `Papers.«arxiv-2209.13638».alphaMuPointingCdf`,
  `Papers.«arxiv-2209.13638».alphaMuPointingRealCdf`
* `Papers.«arxiv-2209.13638».instantaneousSnr`, `Papers.«arxiv-2209.13638».totalChaseSnr`,
  `Papers.«arxiv-2209.13638».typeIMutualInfo`,
  `Papers.«arxiv-2209.13638».chaseCombiningMutualInfo`,
  `Papers.«arxiv-2209.13638».outageProb`

## Source correspondence

* `thz-harq_202107042109.tex` (`\label{sec:sys_mod}`,
  `\label{sec:opa}`):
  - `\eqref{eqn:channel_model}`: `instantaneousSnr`, `totalChaseSnr`.
  - `\eqref{eqn:path gain}`: `thzPathGain`, `thzPathGain_pos`.
  - Section II pointing-error definitions (L90): `pointingZeta`, `pointingMaxFraction`,
    `equivBeamWidthSq`, `pointingShapeParam`.
  - `\eqref{eqn:PDF}`: `alphaMuPointingPdf`.
  - `\eqref{eqn:CDF}`: `alphaMuPointingCdf`, `alphaMuPointingRealCdf`.
  - `\eqref{eqn:harq I}`: `typeIMutualInfo`.
  - `\eqref{eqn:harq cc}`: `chaseCombiningMutualInfo`.
  - `\eqref{eqn:pout}`: `outageProb`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Papers.arxiv_2209_13638

/-! ### 1. Deterministic THz Path Gain and Antenna Misalignment Parameters -/

/-- Deterministic THz path gain `h_l = (c * √(G_t * G_r) / (4 * π * f * d)) * exp(-κ * d / 2)`
accounting for free-space spreading loss and molecular absorption (`\eqref{eqn:path gain}`). -/
def thzPathGain (c G_t G_r f d κ : ℝ) : ℝ :=
  c * Real.sqrt (G_t * G_r) / (4 * Real.pi * f * d) * Real.exp (-(1 / 2 : ℝ) * κ * d)

/-- Unfolding lemma for `thzPathGain`. -/
theorem thzPathGain_def (c G_t G_r f d κ : ℝ) :
    thzPathGain c G_t G_r f d κ =
      c * Real.sqrt (G_t * G_r) / (4 * Real.pi * f * d) * Real.exp (-(1 / 2 : ℝ) * κ * d) := by
  rfl

/-- Positivity of the deterministic THz path gain when physical parameters are positive. -/
theorem thzPathGain_pos {c G_t G_r f d : ℝ} (hc : 0 < c) (hGt : 0 < G_t) (hGr : 0 < G_r)
    (hf : 0 < f) (hd : 0 < d) (κ : ℝ) :
    0 < thzPathGain c G_t G_r f d κ := by
  rw [thzPathGain_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt : 0 < Real.sqrt (G_t * G_r) := Real.sqrt_pos.2 (mul_pos hGt hGr)
  positivity

/-- Normalized beamwidth parameter `ζ = √π * w_{d1} / (√2 * r_1)` in the antenna misalignment
model (Section II). -/
def pointingZeta (w_d r : ℝ) : ℝ :=
  Real.sqrt Real.pi * w_d / (Real.sqrt 2 * r)

/-- Unfolding lemma for `pointingZeta`. -/
theorem pointingZeta_def (w_d r : ℝ) :
    pointingZeta w_d r = Real.sqrt Real.pi * w_d / (Real.sqrt 2 * r) := by
  rfl

/-- Positivity of `pointingZeta` for positive beam footprint radius and receiver radius. -/
theorem pointingZeta_pos {w_d r : ℝ} (hw : 0 < w_d) (hr : 0 < r) :
    0 < pointingZeta w_d r := by
  rw [pointingZeta_def]
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 zero_lt_two
  positivity

/-- Fraction of maximum collected power at radial offset zero: `S_0 = |erf(ζ)|^2`. -/
def pointingMaxFraction (ζ : ℝ) : ℝ :=
  |TauCeti.Real.erf ζ| ^ 2

/-- Unfolding lemma for `pointingMaxFraction`. -/
theorem pointingMaxFraction_def (ζ : ℝ) :
    pointingMaxFraction ζ = |TauCeti.Real.erf ζ| ^ 2 := by
  rfl

/-- Positivity of `pointingMaxFraction` for `0 < ζ`. -/
theorem pointingMaxFraction_pos {ζ : ℝ} (hζ : 0 < ζ) :
    0 < pointingMaxFraction ζ := by
  rw [pointingMaxFraction_def, TauCeti.Real.erf_eq_regularizedGamma_half_sq hζ.le]
  have herf : 0 < TauCeti.regularizedGamma (1 / 2) (ζ ^ 2) :=
    TauCeti.regularizedGamma_pos (by norm_num) (sq_pos_of_pos hζ)
  positivity

/-- Squared equivalent beamwidth radius `w_e^2 = (w_{d1}^2 * √π * erf(ζ)) / (2 * ζ * exp(-ζ^2))`. -/
def equivBeamWidthSq (w_d ζ : ℝ) : ℝ :=
  w_d ^ 2 * Real.sqrt Real.pi * TauCeti.Real.erf ζ / (2 * ζ * Real.exp (-ζ ^ 2))

/-- Unfolding lemma for `equivBeamWidthSq`. -/
theorem equivBeamWidthSq_def (w_d ζ : ℝ) :
    equivBeamWidthSq w_d ζ =
      w_d ^ 2 * Real.sqrt Real.pi * TauCeti.Real.erf ζ / (2 * ζ * Real.exp (-ζ ^ 2)) := by
  rfl

/-- Positivity of `equivBeamWidthSq` for `0 < w_d` and `0 < ζ`. -/
theorem equivBeamWidthSq_pos {w_d ζ : ℝ} (hw : 0 < w_d) (hζ : 0 < ζ) :
    0 < equivBeamWidthSq w_d ζ := by
  rw [equivBeamWidthSq_def, TauCeti.Real.erf_eq_regularizedGamma_half_sq hζ.le]
  have herf : 0 < TauCeti.regularizedGamma (1 / 2) (ζ ^ 2) :=
    TauCeti.regularizedGamma_pos (by norm_num) (sq_pos_of_pos hζ)
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  positivity

/-- Pointing-error shape parameter `ϕ = w_e^2 / (4 * σ_s^2)`. -/
def pointingShapeParam (w_e_sq σ_s : ℝ) : ℝ :=
  w_e_sq / (4 * σ_s ^ 2)

/-- Unfolding lemma for `pointingShapeParam`. -/
theorem pointingShapeParam_def (w_e_sq σ_s : ℝ) :
    pointingShapeParam w_e_sq σ_s = w_e_sq / (4 * σ_s ^ 2) := by
  rfl

/-- Positivity of `pointingShapeParam` for `0 < w_e_sq` and `σ_s ≠ 0`. -/
theorem pointingShapeParam_pos {w_e_sq σ_s : ℝ} (hw : 0 < w_e_sq) (hσ : σ_s ≠ 0) :
    0 < pointingShapeParam w_e_sq σ_s := by
  rw [pointingShapeParam_def]
  have hsq : 0 < σ_s ^ 2 := sq_pos_of_ne_zero hσ
  positivity

/-! ### 2. Combined $\alpha$-$\mu$ Fading and Pointing-Error Envelope PDF and CDF -/

/-- Probability density function `f_{|h_{pf,k}|}(x)` of the combined $\alpha$-$\mu$ fading and
pointing-error channel envelope on `(0, ∞)`, extended by `0` on `(-∞, 0]` (`\eqref{eqn:PDF}`). -/
def alphaMuPointingPdf (α μ ϕ S_0 h_hat x : ℝ) : ℝ :=
  if 0 < x then
    ϕ * μ ^ (ϕ / α) * x ^ (ϕ - 1) / (S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ) *
      Real.upperIncompleteGamma ((α * μ - ϕ) / α) (μ * x ^ α / (S_0 ^ α * h_hat ^ α))
  else 0

/-- Unfolding lemma for `alphaMuPointingPdf`. -/
theorem alphaMuPointingPdf_def (α μ ϕ S_0 h_hat x : ℝ) :
    alphaMuPointingPdf α μ ϕ S_0 h_hat x =
      if 0 < x then
        ϕ * μ ^ (ϕ / α) * x ^ (ϕ - 1) / (S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ) *
          Real.upperIncompleteGamma ((α * μ - ϕ) / α) (μ * x ^ α / (S_0 ^ α * h_hat ^ α))
      else 0 := by
  rfl

/-- Evaluation of `alphaMuPointingPdf` on `(0, ∞)`. -/
@[simp]
theorem alphaMuPointingPdf_of_pos (α μ ϕ S_0 h_hat : ℝ) {x : ℝ} (hx : 0 < x) :
    alphaMuPointingPdf α μ ϕ S_0 h_hat x =
      ϕ * μ ^ (ϕ / α) * x ^ (ϕ - 1) / (S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ) *
        Real.upperIncompleteGamma ((α * μ - ϕ) / α) (μ * x ^ α / (S_0 ^ α * h_hat ^ α)) := by
  rw [alphaMuPointingPdf_def]
  exact ite_eq_left hx

/-- Support vanishing of `alphaMuPointingPdf` on `(-∞, 0]`. -/
@[simp]
theorem alphaMuPointingPdf_of_nonpos (α μ ϕ S_0 h_hat : ℝ) {x : ℝ} (hx : x ≤ 0) :
    alphaMuPointingPdf α μ ϕ S_0 h_hat x = 0 := by
  rw [alphaMuPointingPdf_def]
  exact ite_eq_right (not_lt.2 hx)

/-- Nonnegativity of `alphaMuPointingPdf` for positive shape/scale parameters. -/
theorem alphaMuPointingPdf_nonneg {α μ ϕ S_0 h_hat : ℝ} (hμ : 0 < μ) (hϕ : 0 < ϕ)
    (hS : 0 < S_0) (hh : 0 < h_hat) (x : ℝ) :
    0 ≤ alphaMuPointingPdf α μ ϕ S_0 h_hat x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [alphaMuPointingPdf_of_nonpos _ _ _ _ _ hx]
  · rw [alphaMuPointingPdf_of_pos _ _ _ _ _ hx]
    have hG : 0 < Real.Gamma μ := Real.Gamma_pos_of_pos hμ
    have hU : 0 ≤ Real.upperIncompleteGamma ((α * μ - ϕ) / α)
        (μ * x ^ α / (S_0 ^ α * h_hat ^ α)) :=
      Real.upperIncompleteGamma_nonneg _ _
    positivity

/-- Strict positivity of `alphaMuPointingPdf` on `(0, ∞)`. -/
theorem alphaMuPointingPdf_pos {α μ ϕ S_0 h_hat x : ℝ} (hμ : 0 < μ) (hϕ : 0 < ϕ)
    (hS : 0 < S_0) (hh : 0 < h_hat) (hx : 0 < x) :
    0 < alphaMuPointingPdf α μ ϕ S_0 h_hat x := by
  rw [alphaMuPointingPdf_of_pos _ _ _ _ _ hx]
  have hG : 0 < Real.Gamma μ := Real.Gamma_pos_of_pos hμ
  have harg : 0 < μ * x ^ α / (S_0 ^ α * h_hat ^ α) := by positivity
  have hU : 0 < Real.upperIncompleteGamma ((α * μ - ϕ) / α)
      (μ * x ^ α / (S_0 ^ α * h_hat ^ α)) :=
    Real.upperIncompleteGamma_pos_of_pos_right harg
  positivity

/-- Closed-form cumulative distribution function `F_{|h_{pf,k}|}(x)` of the combined $\alpha$-$\mu$
fading and pointing-error envelope for integer $\mu \ge 1$, extended by `0` on `(-∞, 0]`
(`\eqref{eqn:CDF}`). -/
def alphaMuPointingCdf (α ϕ S_0 h_hat : ℝ) (μ : ℕ) (x : ℝ) : ℝ :=
  if 0 < x then
    1 - ϕ * (μ : ℝ) ^ (ϕ / α) * x ^ ϕ / (α * S_0 ^ ϕ * h_hat ^ ϕ) *
      ∑ n ∈ Finset.range μ, (1 / (n.factorial : ℝ)) *
        Real.upperIncompleteGamma ((α * (n : ℝ) - ϕ) / α)
          ((μ : ℝ) * x ^ α / (S_0 ^ α * h_hat ^ α))
  else 0

/-- Unfolding lemma for `alphaMuPointingCdf`. -/
theorem alphaMuPointingCdf_def (α ϕ S_0 h_hat : ℝ) (μ : ℕ) (x : ℝ) :
    alphaMuPointingCdf α ϕ S_0 h_hat μ x =
      if 0 < x then
        1 - ϕ * (μ : ℝ) ^ (ϕ / α) * x ^ ϕ / (α * S_0 ^ ϕ * h_hat ^ ϕ) *
          ∑ n ∈ Finset.range μ, (1 / (n.factorial : ℝ)) *
            Real.upperIncompleteGamma ((α * (n : ℝ) - ϕ) / α)
              ((μ : ℝ) * x ^ α / (S_0 ^ α * h_hat ^ α))
      else 0 := by
  rfl

/-- Evaluation of `alphaMuPointingCdf` on `(0, ∞)`. -/
@[simp]
theorem alphaMuPointingCdf_of_pos (α ϕ S_0 h_hat : ℝ) (μ : ℕ) {x : ℝ} (hx : 0 < x) :
    alphaMuPointingCdf α ϕ S_0 h_hat μ x =
      1 - ϕ * (μ : ℝ) ^ (ϕ / α) * x ^ ϕ / (α * S_0 ^ ϕ * h_hat ^ ϕ) *
        ∑ n ∈ Finset.range μ, (1 / (n.factorial : ℝ)) *
          Real.upperIncompleteGamma ((α * (n : ℝ) - ϕ) / α)
            ((μ : ℝ) * x ^ α / (S_0 ^ α * h_hat ^ α)) := by
  rw [alphaMuPointingCdf_def]
  exact ite_eq_left hx

/-- Vanishing of `alphaMuPointingCdf` on `(-∞, 0]`. -/
@[simp]
theorem alphaMuPointingCdf_of_nonpos (α ϕ S_0 h_hat : ℝ) (μ : ℕ) {x : ℝ} (hx : x ≤ 0) :
    alphaMuPointingCdf α ϕ S_0 h_hat μ x = 0 := by
  rw [alphaMuPointingCdf_def]
  exact ite_eq_right (not_lt.2 hx)

/-- General real-$\mu$ cumulative distribution function
`F_{|h_{pf,k}|}(x) = ∫ t in (0, x], f_{|h_{pf,k}|}(t)` for arbitrary real $\mu > 0$, agreeing
with `alphaMuPointingCdf` whenever $\mu \in \mathbb{N}$ with $\mu \ge 1$. -/
def alphaMuPointingRealCdf (α μ ϕ S_0 h_hat x : ℝ) : ℝ :=
  if 0 < x then ∫ t in Ioc 0 x, alphaMuPointingPdf α μ ϕ S_0 h_hat t else 0

/-- Unfolding lemma for `alphaMuPointingRealCdf`. -/
theorem alphaMuPointingRealCdf_def (α μ ϕ S_0 h_hat x : ℝ) :
    alphaMuPointingRealCdf α μ ϕ S_0 h_hat x =
      if 0 < x then ∫ t in Ioc 0 x, alphaMuPointingPdf α μ ϕ S_0 h_hat t else 0 := by
  rfl

/-- Evaluation of `alphaMuPointingRealCdf` on `(0, ∞)`. -/
@[simp]
theorem alphaMuPointingRealCdf_of_pos (α μ ϕ S_0 h_hat : ℝ) {x : ℝ} (hx : 0 < x) :
    alphaMuPointingRealCdf α μ ϕ S_0 h_hat x =
      ∫ t in Ioc 0 x, alphaMuPointingPdf α μ ϕ S_0 h_hat t := by
  rw [alphaMuPointingRealCdf_def]
  exact ite_eq_left hx

/-- Vanishing of `alphaMuPointingRealCdf` on `(-∞, 0]`. -/
@[simp]
theorem alphaMuPointingRealCdf_of_nonpos (α μ ϕ S_0 h_hat : ℝ) {x : ℝ} (hx : x ≤ 0) :
    alphaMuPointingRealCdf α μ ϕ S_0 h_hat x = 0 := by
  rw [alphaMuPointingRealCdf_def]
  exact ite_eq_right (not_lt.2 hx)

/-! ### 3. Instantaneous SNR, HARQ Mutual Information, and Outage Probability -/

/-- Instantaneous received SNR `γ_k = ρ * |h_l|^2 * |h_{pf,k}|^2` at the `k`-th HARQ round
(`\eqref{eqn:channel_model}`). -/
def instantaneousSnr (ρ h_l h_pf : ℝ) : ℝ :=
  ρ * h_l ^ 2 * h_pf ^ 2

/-- Unfolding lemma for `instantaneousSnr`. -/
theorem instantaneousSnr_def (ρ h_l h_pf : ℝ) :
    instantaneousSnr ρ h_l h_pf = ρ * h_l ^ 2 * h_pf ^ 2 := by
  rfl

/-- Nonnegativity of `instantaneousSnr` for `0 ≤ ρ`. -/
theorem instantaneousSnr_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (h_l h_pf : ℝ) :
    0 ≤ instantaneousSnr ρ h_l h_pf := by
  rw [instantaneousSnr_def]
  positivity

/-- Combined post-MRC SNR `γ = ∑_{k = 1}^M ρ * |h_l|^2 * |h_{pf,k}|^2` after `M` rounds of
HARQ-CC (`\eqref{eqn:mgf}`). -/
def totalChaseSnr {M : ℕ} (ρ h_l : ℝ) (g : Fin M → ℝ) : ℝ :=
  ∑ k : Fin M, instantaneousSnr ρ h_l (g k)

/-- Unfolding lemma for `totalChaseSnr`. -/
theorem totalChaseSnr_def {M : ℕ} (ρ h_l : ℝ) (g : Fin M → ℝ) :
    totalChaseSnr ρ h_l g = ∑ k : Fin M, instantaneousSnr ρ h_l (g k) := by
  rfl

/-- Nonnegativity of `totalChaseSnr` for `0 ≤ ρ`. -/
theorem totalChaseSnr_nonneg {M : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (h_l : ℝ) (g : Fin M → ℝ) :
    0 ≤ totalChaseSnr ρ h_l g := by
  rw [totalChaseSnr_def]
  exact Finset.sum_nonneg fun k _ ↦ instantaneousSnr_nonneg hρ h_l (g k)

/-- Accumulated mutual information `I^{Type-I} = max_{k = 1..M} log_2(1 + ρ |h_l|^2 |h_{pf,k}|^2)`
after `M` rounds of Type-I HARQ (`\eqref{eqn:harq I}`), with value `0` when `M = 0`. -/
def typeIMutualInfo {M : ℕ} (ρ h_l : ℝ) (g : Fin M → ℝ) : ℝ :=
  if hM : 0 < M then
    Finset.univ.sup' (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hM))
      fun k : Fin M ↦ Real.logb 2 (1 + instantaneousSnr ρ h_l (g k))
  else 0

/-- Unfolding lemma for `typeIMutualInfo` when `0 < M`. -/
theorem typeIMutualInfo_of_pos {M : ℕ} (hM : 0 < M) (ρ h_l : ℝ) (g : Fin M → ℝ) :
    typeIMutualInfo ρ h_l g =
      Finset.univ.sup' (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hM))
        fun k : Fin M ↦ Real.logb 2 (1 + instantaneousSnr ρ h_l (g k)) := by
  rw [typeIMutualInfo, dite_eq_left hM]

/-- Accumulated mutual information `I^{CC} = log_2(1 + ∑_{k = 1}^M ρ |h_l|^2 |h_{pf,k}|^2)`
after `M` rounds of HARQ with Chase combining (`\eqref{eqn:harq cc}`). -/
def chaseCombiningMutualInfo {M : ℕ} (ρ h_l : ℝ) (g : Fin M → ℝ) : ℝ :=
  Real.logb 2 (1 + totalChaseSnr ρ h_l g)

/-- Unfolding lemma for `chaseCombiningMutualInfo`. -/
theorem chaseCombiningMutualInfo_def {M : ℕ} (ρ h_l : ℝ) (g : Fin M → ℝ) :
    chaseCombiningMutualInfo ρ h_l g = Real.logb 2 (1 + totalChaseSnr ρ h_l g) := by
  rfl

/-- Outage probability `P_{out} = Pr{I < R}` (`\eqref{eqn:pout}`). -/
def outageProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (I : Ω → ℝ) (R : ℝ) : ℝ :=
  P.real {ω | I ω < R}

/-- Unfolding lemma for `outageProb`. -/
theorem outageProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (I : Ω → ℝ) (R : ℝ) :
    outageProb P I R = P.real {ω | I ω < R} := by
  rfl

/-! ### 4. High-SNR Asymptotic Outage, Combining Gain, and Diversity Order Definitions -/

/-- High-SNR asymptotic outage probability expression for Type-I HARQ-aided THz communications
(`\eqref{eqn:asy I}`), branching on the sign of `α * μ - ϕ`. -/
def typeIAsymptoticOutage (α μ ϕ S_0 h_hat h_l R : ℝ) (M : ℕ) (ρ : ℝ) : ℝ :=
  if 0 < α * μ - ϕ then
    ((Real.Gamma ((α * μ - ϕ) / α) * μ ^ (ϕ / α) * (2 ^ R - 1) ^ (ϕ / 2)) /
      (Real.Gamma μ * h_hat ^ ϕ * S_0 ^ ϕ * |h_l| ^ ϕ * ρ ^ (ϕ / 2))) ^ M
  else
    ((ϕ * μ ^ (μ - 1) * (2 ^ R - 1) ^ (α * μ / 2)) /
      (Real.Gamma μ * (ϕ - α * μ) * h_hat ^ (α * μ) * S_0 ^ (α * μ) * |h_l| ^ (α * μ) *
        ρ ^ (α * μ / 2))) ^ M

/-- Unfolding lemma for `typeIAsymptoticOutage` in the pointing-error-dominated regime
`0 < α * μ - ϕ` (`\eqref{eqn:asy I}`). -/
@[simp]
theorem typeIAsymptoticOutage_of_pos {α μ ϕ : ℝ} (h : 0 < α * μ - ϕ)
    (S_0 h_hat h_l R : ℝ) (M : ℕ) (ρ : ℝ) :
    typeIAsymptoticOutage α μ ϕ S_0 h_hat h_l R M ρ =
      ((Real.Gamma ((α * μ - ϕ) / α) * μ ^ (ϕ / α) * (2 ^ R - 1) ^ (ϕ / 2)) /
        (Real.Gamma μ * h_hat ^ ϕ * S_0 ^ ϕ * |h_l| ^ ϕ * ρ ^ (ϕ / 2))) ^ M := by
  rw [typeIAsymptoticOutage]
  exact ite_eq_left h

/-- Unfolding lemma for `typeIAsymptoticOutage` in the fading-dominated regime `α * μ - ϕ < 0`
(`\eqref{eqn:asy I}`). -/
@[simp]
theorem typeIAsymptoticOutage_of_neg {α μ ϕ : ℝ} (h : α * μ - ϕ < 0)
    (S_0 h_hat h_l R : ℝ) (M : ℕ) (ρ : ℝ) :
    typeIAsymptoticOutage α μ ϕ S_0 h_hat h_l R M ρ =
      ((ϕ * μ ^ (μ - 1) * (2 ^ R - 1) ^ (α * μ / 2)) /
        (Real.Gamma μ * (ϕ - α * μ) * h_hat ^ (α * μ) * S_0 ^ (α * μ) * |h_l| ^ (α * μ) *
          ρ ^ (α * μ / 2))) ^ M := by
  rw [typeIAsymptoticOutage]
  exact ite_eq_right (not_lt.2 h.le)

/-- High-SNR Chase combining gain factor `η` relating HARQ-CC and Type-I HARQ asymptotic outage
probabilities (`\eqref{eqn:eta}`). -/
def chaseCombiningGain (α μ ϕ : ℝ) (M : ℕ) : ℝ :=
  if 0 < α * μ - ϕ then
    (Real.Gamma (ϕ / 2 + 1)) ^ M / Real.Gamma (ϕ * (M : ℝ) / 2 + 1)
  else
    (Real.Gamma (μ * α / 2 + 1)) ^ M / Real.Gamma (μ * α * (M : ℝ) / 2 + 1)

/-- Unfolding lemma for `chaseCombiningGain` when `0 < α * μ - ϕ` (`\eqref{eqn:eta}`). -/
@[simp]
theorem chaseCombiningGain_of_pos {α μ ϕ : ℝ} (h : 0 < α * μ - ϕ) (M : ℕ) :
    chaseCombiningGain α μ ϕ M =
      (Real.Gamma (ϕ / 2 + 1)) ^ M / Real.Gamma (ϕ * (M : ℝ) / 2 + 1) := by
  rw [chaseCombiningGain]
  exact ite_eq_left h

/-- Unfolding lemma for `chaseCombiningGain` when `α * μ - ϕ < 0` (`\eqref{eqn:eta}`). -/
@[simp]
theorem chaseCombiningGain_of_neg {α μ ϕ : ℝ} (h : α * μ - ϕ < 0) (M : ℕ) :
    chaseCombiningGain α μ ϕ M =
      (Real.Gamma (μ * α / 2 + 1)) ^ M / Real.Gamma (μ * α * (M : ℝ) / 2 + 1) := by
  rw [chaseCombiningGain]
  exact ite_eq_right (not_lt.2 h.le)

/-- Predicate asserting that an SNR-indexed outage curve `P_out : ℝ → ℝ` has diversity order `d`
(`d = -lim_{ρ → ∞} log P_out(ρ) / log ρ`, `\eqref{eqn:div}`). -/
def HasDiversityOrder (P_out : ℝ → ℝ) (d : ℝ) : Prop :=
  Tendsto (fun ρ : ℝ ↦ -Real.log (P_out ρ) / Real.log ρ) atTop (𝓝 d)

/-- Unfolding lemma for `HasDiversityOrder`. -/
@[simp]
theorem hasDiversityOrder_iff (P_out : ℝ → ℝ) (d : ℝ) :
    HasDiversityOrder P_out d ↔
      Tendsto (fun ρ : ℝ ↦ -Real.log (P_out ρ) / Real.log ρ) atTop (𝓝 d) :=
  Iff.rfl

/-- Diversity order functional `d = -lim_{ρ → ∞} log P_out(ρ) / log ρ` (`\eqref{eqn:div}`). -/
def diversityOrder (P_out : ℝ → ℝ) : ℝ :=
  limUnder atTop (fun ρ : ℝ ↦ -Real.log (P_out ρ) / Real.log ρ)

/-- Unfolding lemma for `diversityOrder`. -/
theorem diversityOrder_def (P_out : ℝ → ℝ) :
    diversityOrder P_out = limUnder atTop (fun ρ : ℝ ↦ -Real.log (P_out ρ) / Real.log ρ) := by
  rfl

/-- Evaluation of `diversityOrder` from `HasDiversityOrder`. -/
theorem HasDiversityOrder.diversityOrder_eq {P_out : ℝ → ℝ} {d : ℝ}
    (h : HasDiversityOrder P_out d) : diversityOrder P_out = d :=
  h.limUnder_eq

/-- Closed-form diversity order `d^{Type-I}` of HARQ-aided THz communications
(`\eqref{eqn:d_I}`). -/
def typeIDiversityOrder (α μ ϕ : ℝ) (M : ℕ) : ℝ :=
  if 0 < α * μ - ϕ then ϕ * (M : ℝ) / 2 else α * μ * (M : ℝ) / 2

/-- Unfolding lemma for `typeIDiversityOrder` when `0 < α * μ - ϕ` (`\eqref{eqn:d_I}`). -/
@[simp]
theorem typeIDiversityOrder_of_pos {α μ ϕ : ℝ} (h : 0 < α * μ - ϕ) (M : ℕ) :
    typeIDiversityOrder α μ ϕ M = ϕ * (M : ℝ) / 2 := by
  rw [typeIDiversityOrder]
  exact ite_eq_left h

/-- Unfolding lemma for `typeIDiversityOrder` when `α * μ - ϕ < 0` (`\eqref{eqn:d_I}`). -/
@[simp]
theorem typeIDiversityOrder_of_neg {α μ ϕ : ℝ} (h : α * μ - ϕ < 0) (M : ℕ) :
    typeIDiversityOrder α μ ϕ M = α * μ * (M : ℝ) / 2 := by
  rw [typeIDiversityOrder]
  exact ite_eq_right (not_lt.2 h.le)

end Papers.arxiv_2209_13638

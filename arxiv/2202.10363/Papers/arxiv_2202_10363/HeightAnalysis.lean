module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Aghazadeh Ayoubi, Umberto Spagnolini,
   "Performance of dense wireless networks in 5G and beyond using stochastic geometry",
   arXiv:2202.10363 (v1), https://arxiv.org/abs/2202.10363. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_10363.ArrayCases

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# AP Height Analysis, Mean Interference, and Received Signal Power (`arXiv:2202.10363v1`)

This module formalizes Section 3.3 (`Content/CF.tex`, "Analysis of AP height", lines 162–171) of
Reza Aghazadeh Ayoubi and Umberto Spagnolini, *Performance of dense wireless networks in 5G and
beyond using stochastic geometry* (`arXiv:2202.10363v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2202_10363.meanLosInterferenceUCA`,
  `Papers.arxiv_2202_10363.meanLosInterferenceUCA_alpha_form`,
  `Papers.arxiv_2202_10363.integrable_losInterference_uca`,
  `Papers.arxiv_2202_10363.expectation_losInterference_uca_eq`: repaired closed-form mean
  aggregated LOS interference `π λ / (b - 1) · (h²)^{1 - b} · β̄² · Ḡ_c²`, its `α = b⁻¹`
  rewriting `π λ (α / (1 - α)) · (h²)^{1 - b} · β̄² · Ḡ_c²`, sample-mean integrability, and exact
  Campbell-theorem expectation identity on `ℂ × ℝ`.
- `Papers.arxiv_2202_10363.meanLosInterferenceUCA_antitone_h`,
  `Papers.arxiv_2202_10363.meanLosInterferenceUCA_strictAnti_h`,
  `Papers.arxiv_2202_10363.meanLosInterferenceUCA_mono_lam`: height antitonicity and density
  monotonicity of mean aggregated interference (`CF.tex:167`).
- `Papers.arxiv_2202_10363.meanLosInterferenceUCAPaper`,
  `Papers.arxiv_2202_10363.erratum_meanInterf_neg_and_false`,
  `Papers.arxiv_2202_10363.erratum_meanInterf_witness`: disproof of `eq:MeanInterf`
  (`CF.tex:165`), whose `(π λ α² / (α - 1))` factor makes `meanLosInterferenceUCAPaper < 0`
  against `0 < 𝔼[I]`, plus a concrete joint non-vacuity witness.
- `Papers.arxiv_2202_10363.receivedUserPower`,
  `Papers.arxiv_2202_10363.receivedUserPower_antitone_h`,
  `Papers.arxiv_2202_10363.serviceProb_eq_receivedUserPower`: useful received signal power
  `P_rx = |β₀|² / (R₀² + h²)^b` (`eq:UserPower`, `CF.tex:169`), height antitonicity, and the
  normalized-gain service probability identity.

## Source correspondence (`arXiv:2202.10363v1`)

- `Content/CF.tex`, Section 3.3 (`Analysis of AP height`): `eq:MeanInterf`, `eq:UserPower`, height
  and density monotonicity.

## Formalization Notes

- `eq:MeanInterf` (`Content/CF.tex:165`) prints `(π λ α² / (α - 1)) (h²)^{1 - b} β̄² Ḡ_c²`,
  which is strictly negative for `α = 1/b ∈ (0, 1)` and has an extra factor of `α`; the true
  mean is `π λ (α / (1 - α)) (h²)^{1 - b} β̄² Ḡ_c² = (π λ / (b - 1)) (h²)^{1 - b} β̄² Ḡ_c²`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability Real Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2202_10363

/-! ### Repaired mean interference power and AP-height / density monotonicity -/

/-- Repaired mean aggregated LOS interference for a continuous-azimuth UCA (`CF.tex:165`,
`eq:MeanInterf`): `(π λ / (b - 1)) · (h²)^{1 - b} · β̄² · Ḡ_c²`. -/
def meanLosInterferenceUCA (lam b h βMean GcMeanSq : ℝ) : ℝ :=
  Real.pi * lam / (b - 1) * (h ^ 2) ^ (1 - b) * βMean * GcMeanSq

theorem meanLosInterferenceUCA_def (lam b h βMean GcMeanSq : ℝ) :
    meanLosInterferenceUCA lam b h βMean GcMeanSq =
      Real.pi * lam / (b - 1) * (h ^ 2) ^ (1 - b) * βMean * GcMeanSq := by
  rfl

/-- Equivalent `α = b⁻¹` form of `meanLosInterferenceUCA`:
`π λ (α / (1 - α)) · (h²)^{1 - b} · β̄² · Ḡ_c²`, contrasting with `α² / (α - 1)` in
`eq:MeanInterf` (`CF.tex:165`). -/
theorem meanLosInterferenceUCA_alpha_form (lam : ℝ) {b : ℝ} (hb0 : b ≠ 0) (hb1 : b ≠ 1)
    (h βMean GcMeanSq : ℝ) :
    let α : ℝ := b⁻¹
    meanLosInterferenceUCA lam b h βMean GcMeanSq =
      Real.pi * lam * (α / (1 - α)) * (h ^ 2) ^ (1 - b) * βMean * GcMeanSq := by
  intro α
  have hα_ne : 1 - α ≠ 0 := by
    intro h0
    have hinv : α = 1 := sub_eq_zero.mp h0 |>.symm
    have : b = 1 := by simpa [α] using congrArg Inv.inv hinv
    exact hb1 this
  have hbm1 : b - 1 ≠ 0 := sub_ne_zero.mpr hb1
  have hid : (b - 1)⁻¹ = α / (1 - α) := by
    dsimp only [α]
    field_simp [hb0, hbm1, hα_ne]
  rw [meanLosInterferenceUCA_def, div_eq_mul_inv, mul_assoc Real.pi lam _, hid]
  ring

theorem meanLosInterferenceUCA_nonneg {lam b h βMean GcMeanSq : ℝ} (hlam : 0 ≤ lam)
    (hb : 1 < b) (hh : h ≠ 0) (hβ : 0 ≤ βMean) (hG : 0 ≤ GcMeanSq) :
    0 ≤ meanLosInterferenceUCA lam b h βMean GcMeanSq := by
  rw [meanLosInterferenceUCA_def]
  have hb1 : 0 < b - 1 := sub_pos.mpr hb
  have hpow : 0 ≤ (h ^ 2) ^ (1 - b) := (Real.rpow_pos_of_pos (sq_pos_of_ne_zero hh) _).le
  positivity

theorem meanLosInterferenceUCA_pos {lam b h βMean GcMeanSq : ℝ} (hlam : 0 < lam)
    (hb : 1 < b) (hh : h ≠ 0) (hβ : 0 < βMean) (hG : 0 < GcMeanSq) :
    0 < meanLosInterferenceUCA lam b h βMean GcMeanSq := by
  rw [meanLosInterferenceUCA_def]
  have hb1 : 0 < b - 1 := sub_pos.mpr hb
  have hpow : 0 < (h ^ 2) ^ (1 - b) := Real.rpow_pos_of_pos (sq_pos_of_ne_zero hh) _
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Antitonicity of mean UCA interference in positive AP height `h` (`CF.tex:167`). -/
theorem meanLosInterferenceUCA_antitone_h {lam b βMean GcMeanSq : ℝ} (hlam : 0 ≤ lam)
    (hb : 1 < b) (hβ : 0 ≤ βMean) (hG : 0 ≤ GcMeanSq) {h₁ h₂ : ℝ} (hh₁ : 0 < h₁)
    (hh : h₁ ≤ h₂) :
    meanLosInterferenceUCA lam b h₂ βMean GcMeanSq ≤
      meanLosInterferenceUCA lam b h₁ βMean GcMeanSq := by
  rw [meanLosInterferenceUCA_def, meanLosInterferenceUCA_def]
  have hpow_le : (h₂ ^ 2) ^ (1 - b) ≤ (h₁ ^ 2) ^ (1 - b) := by
    rw [show (1 - b : ℝ) = -(b - 1) by ring, Real.rpow_neg (sq_nonneg h₂),
      Real.rpow_neg (sq_nonneg h₁), inv_le_inv₀
      (Real.rpow_pos_of_pos (sq_pos_of_pos (hh₁.trans_le hh)) _)
      (Real.rpow_pos_of_pos (sq_pos_of_pos hh₁) _)]
    exact Real.rpow_le_rpow (sq_nonneg h₁) (pow_le_pow_left₀ hh₁.le hh 2) (sub_pos.mpr hb).le
  have hb1 : 0 < b - 1 := sub_pos.mpr hb
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  have hpref : 0 ≤ Real.pi * lam / (b - 1) := div_nonneg (mul_nonneg hpi hlam) hb1.le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow_le hpref) hβ) hG

/-- Strict antitonicity of mean UCA interference in positive AP height `h` when all factors are
positive (`CF.tex:167`). -/
theorem meanLosInterferenceUCA_strictAnti_h {lam b βMean GcMeanSq : ℝ} (hlam : 0 < lam)
    (hb : 1 < b) (hβ : 0 < βMean) (hG : 0 < GcMeanSq) {h₁ h₂ : ℝ} (hh₁ : 0 < h₁)
    (hh : h₁ < h₂) :
    meanLosInterferenceUCA lam b h₂ βMean GcMeanSq <
      meanLosInterferenceUCA lam b h₁ βMean GcMeanSq := by
  rw [meanLosInterferenceUCA_def, meanLosInterferenceUCA_def]
  have hpow_lt : (h₂ ^ 2) ^ (1 - b) < (h₁ ^ 2) ^ (1 - b) := by
    rw [show (1 - b : ℝ) = -(b - 1) by ring, Real.rpow_neg (sq_nonneg h₂),
      Real.rpow_neg (sq_nonneg h₁), inv_lt_inv₀
      (Real.rpow_pos_of_pos (sq_pos_of_pos (hh₁.trans hh)) _)
      (Real.rpow_pos_of_pos (sq_pos_of_pos hh₁) _)]
    exact Real.rpow_lt_rpow (sq_nonneg h₁) (pow_lt_pow_left₀ hh hh₁.le two_ne_zero)
      (sub_pos.mpr hb)
  have hb1 : 0 < b - 1 := sub_pos.mpr hb
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpref : 0 < Real.pi * lam / (b - 1) := div_pos (mul_pos hpi hlam) hb1
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left hpow_lt hpref) hβ) hG

/-- Monotonicity of mean UCA interference in interferer density `λ` (`CF.tex:167`). -/
theorem meanLosInterferenceUCA_mono_lam {b h βMean GcMeanSq : ℝ} (hb : 1 < b) (hh : h ≠ 0)
    (hβ : 0 ≤ βMean) (hG : 0 ≤ GcMeanSq) {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) :
    meanLosInterferenceUCA lam₁ b h βMean GcMeanSq ≤
      meanLosInterferenceUCA lam₂ b h βMean GcMeanSq := by
  rw [meanLosInterferenceUCA_def, meanLosInterferenceUCA_def]
  have hb1 : 0 < b - 1 := sub_pos.mpr hb
  have hpow : 0 ≤ (h ^ 2) ^ (1 - b) := (Real.rpow_pos_of_pos (sq_pos_of_ne_zero hh) _).le
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  gcongr

/-! ### Radial and planar first-moment integrals for Campbell's formula -/

/-- Half-line radial integrability and evaluation `∫₀^∞ r / (r² + h²)^b dr = (h²)^{1-b} / (2(b-1))`
for `1 < b` and `h ≠ 0`. -/
theorem integral_Ioi_r_div_sq_add_sq_rpow {b h : ℝ} (hb : 1 < b) (hh : h ≠ 0) :
    IntegrableOn (fun r : ℝ ↦ r / (r ^ 2 + h ^ 2) ^ b) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), r / (r ^ 2 + h ^ 2) ^ b) = (h ^ 2) ^ (1 - b) / (2 * (b - 1)) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hb1 : 0 < b - 1 := sub_pos.mpr hb
  have hh_pos : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  have hint : IntegrableOn (fun r : ℝ ↦ r / (r ^ 2 + h ^ 2) ^ b) (Ioi 0) := by
    have h1 : IntegrableOn (fun r : ℝ ↦ r / (r ^ 2 + h ^ 2) ^ b) (Ioc 0 1) := by
      have hcont : ContinuousOn (fun r : ℝ ↦ r / (r ^ 2 + h ^ 2) ^ b) (uIcc 0 1) := by
        rw [uIcc_of_le zero_le_one]
        refine ContinuousOn.div continuousOn_id
          (ContinuousOn.rpow_const (by fun_prop) fun r _ ↦ Or.inl (by positivity)) ?_
        intro r _
        exact (Real.rpow_pos_of_pos (by positivity) b).ne'
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        hcont.intervalIntegrable
    have h2 : IntegrableOn (fun r : ℝ ↦ r / (r ^ 2 + h ^ 2) ^ b) (Ioi 1) := by
      have hmeas : Measurable fun r : ℝ ↦ r / (r ^ 2 + h ^ 2) ^ b :=
        measurable_id.div (((measurable_id.pow_const 2).add measurable_const).pow_const b)
      refine (integrableOn_Ioi_rpow_of_lt (by linarith : 1 - 2 * b < -1) one_pos).mono'
        hmeas.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 1 < r)
      have hr0 : 0 < r := zero_lt_one.trans hr
      rw [Real.norm_of_nonneg (div_nonneg hr0.le (Real.rpow_nonneg (by positivity) _))]
      have hden : r ^ (2 * b) ≤ (r ^ 2 + h ^ 2) ^ b := by
        calc
          r ^ (2 * b) = (r ^ 2) ^ b := by
            rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le]; simp
          _ ≤ (r ^ 2 + h ^ 2) ^ b :=
            Real.rpow_le_rpow (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _)) hb0.le
      calc
        r / (r ^ 2 + h ^ 2) ^ b ≤ r / r ^ (2 * b) := by gcongr
        _ = r ^ (1 : ℝ) * r ^ (-(2 * b)) := by
          rw [div_eq_mul_inv, Real.rpow_neg hr0.le, Real.rpow_one]
        _ = r ^ (1 - 2 * b) := by rw [← Real.rpow_add hr0, sub_eq_add_neg]
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
    exact h1.union h2
  have hlim : Tendsto (fun R : ℝ ↦ ∫ r in (0 : ℝ)..R, r / (r ^ 2 + h ^ 2) ^ b) atTop
      (𝓝 (∫ r in Ioi (0 : ℝ), r / (r ^ 2 + h ^ 2) ^ b)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have heval : ∀ᶠ R : ℝ in atTop,
      (∫ r in (0 : ℝ)..R, r / (r ^ 2 + h ^ 2) ^ b) =
        (h ^ 2) ^ (1 - b) / (2 * (b - 1)) - (R ^ 2 + h ^ 2) ^ (1 - b) / (2 * (b - 1)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R _
    have hderiv : ∀ r ∈ uIcc (0 : ℝ) R,
        HasDerivAt (fun x : ℝ ↦ -((x ^ 2 + h ^ 2) ^ (1 - b)) / (2 * (b - 1)))
          (r / (r ^ 2 + h ^ 2) ^ b) r := by
      intro r _
      have hinner : HasDerivAt (fun x : ℝ ↦ x ^ 2 + h ^ 2) (2 * r) r := by
        simpa using (hasDerivAt_pow 2 r).add_const (h ^ 2)
      have hpow := ((HasDerivAt.rpow_const hinner (p := 1 - b)
        (Or.inl (by positivity))).neg).div_const (2 * (b - 1))
      refine hpow.congr_deriv ?_
      rw [show (1 - b - 1 : ℝ) = -b by ring, Real.rpow_neg (by positivity)]
      field_simp [hb1.ne']
      ring
    have hcont : ContinuousOn (fun r : ℝ ↦ r / (r ^ 2 + h ^ 2) ^ b) (uIcc 0 R) := by
      refine ContinuousOn.div continuousOn_id
        (ContinuousOn.rpow_const (by fun_prop) fun r _ ↦ Or.inl (by positivity)) ?_
      intro r _
      exact (Real.rpow_pos_of_pos (by positivity) b).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    ring
  have hrhs : Tendsto
      (fun R : ℝ ↦ (h ^ 2) ^ (1 - b) / (2 * (b - 1)) - (R ^ 2 + h ^ 2) ^ (1 - b) / (2 * (b - 1)))
      atTop (𝓝 ((h ^ 2) ^ (1 - b) / (2 * (b - 1)))) := by
    have hpow : Tendsto (fun R : ℝ ↦ (R ^ 2 + h ^ 2) ^ (1 - b)) atTop (𝓝 0) := by
      have h1b : (fun R : ℝ ↦ (R ^ 2 + h ^ 2) ^ (1 - b)) =
          fun R ↦ (R ^ 2 + h ^ 2) ^ (-(b - 1)) := by
        ext R
        congr 1
        ring
      rw [h1b]
      exact (tendsto_rpow_neg_atTop hb1).comp
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub (hpow.div_const (2 * (b - 1)))
  exact ⟨hint, tendsto_nhds_unique (hlim.congr' heval) hrhs⟩

/-- Half-line radial divergence at `b = 1`: `r / (r² + h²)` is not integrable on `Ioi 0`,
certifying why `1 < b` is required for finite mean planar interference (`CF.tex:165`). -/
theorem not_integrableOn_Ioi_r_div_sq_add_sq_one (h : ℝ) :
    ¬ IntegrableOn (fun r : ℝ ↦ r / (r ^ 2 + h ^ 2)) (Ioi 0) := by
  intro hint
  let R₀ : ℝ := max 1 |h|
  have hR₀ : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_left 1 |h|)
  have hint_sub : IntegrableOn (fun r : ℝ ↦ r / (r ^ 2 + h ^ 2)) (Ioi R₀) :=
    hint.mono_set (Ioi_subset_Ioi hR₀.le)
  have hint_inv : IntegrableOn (fun r : ℝ ↦ (2 : ℝ)⁻¹ * r ^ (-1 : ℝ)) (Ioi R₀) := by
    have hmeas_inv : Measurable fun r : ℝ ↦ (2 : ℝ)⁻¹ * r ^ (-1 : ℝ) :=
      measurable_const.mul (measurable_id.pow_const (-1 : ℝ))
    refine hint_sub.mono' hmeas_inv.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : R₀ < r)
    have hr0 : 0 < r := hR₀.trans hr
    have hh_le : h ^ 2 ≤ r ^ 2 := by
      rw [← sq_abs h]
      exact pow_le_pow_left₀ (abs_nonneg h) ((le_max_right 1 |h|).trans hr.le) 2
    have hnn : 0 ≤ (2 : ℝ)⁻¹ * r ^ (-1 : ℝ) := by positivity
    rw [Real.norm_of_nonneg hnn, Real.rpow_neg_one]
    calc
      (2 : ℝ)⁻¹ * r⁻¹ = r / (2 * r ^ 2) := by field_simp [hr0.ne']
      _ ≤ r / (r ^ 2 + h ^ 2) := div_le_div_of_nonneg_left hr0.le (by positivity) (by linarith)
  have hpow : IntegrableOn (fun r : ℝ ↦ r ^ (-1 : ℝ)) (Ioi R₀) := by
    rw [IntegrableOn]
    simpa [mul_assoc] using hint_inv.const_mul (2 : ℝ)
  rw [integrableOn_Ioi_rpow_iff hR₀] at hpow
  linarith

/-- Planar integrability and polar-coordinate integral of `G_c(arg z)² / (‖z‖² + h²)^b` for
bounded measurable `2π`-periodic `G_c`, `1 < b`, and `h ≠ 0`. -/
theorem integral_azimuthGain_sq_div_rpow {b h : ℝ} (hb : 1 < b) (hh : h ≠ 0) {Gc : ℝ → ℝ}
    (hGc : Measurable Gc) (hper : Function.Periodic Gc (2 * Real.pi)) {MG : ℝ}
    (hMG : ∀ φ, |Gc φ| ≤ MG) :
    Integrable (fun z : ℂ ↦ (Gc (Complex.arg z)) ^ 2 / (‖z‖ ^ 2 + h ^ 2) ^ b) volume ∧
      (∫ z : ℂ, (Gc (Complex.arg z)) ^ 2 / (‖z‖ ^ 2 + h ^ 2) ^ b) =
        Real.pi / (b - 1) * (h ^ 2) ^ (1 - b) * angularMeanPowerGain Gc 1 := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  obtain ⟨hr_int, hr_val⟩ := integral_Ioi_r_div_sq_add_sq_rpow hb hh
  have hmeas_z : Measurable fun z : ℂ ↦ (Gc (Complex.arg z)) ^ 2 / (‖z‖ ^ 2 + h ^ 2) ^ b :=
    ((hGc.comp Complex.measurable_arg).pow_const 2).div
      (((continuous_norm.measurable.pow_const 2).add measurable_const).pow_const b)
  have hdom_z : Integrable (fun z : ℂ ↦ MG ^ 2 / (‖z‖ ^ 2 + h ^ 2) ^ b) volume := by
    have hmeas_d : Measurable fun z : ℂ ↦ MG ^ 2 / (‖z‖ ^ 2 + h ^ 2) ^ b :=
      measurable_const.div
        (((continuous_norm.measurable.pow_const 2).add measurable_const).pow_const b)
    refine ⟨hmeas_d.aestronglyMeasurable, ?_⟩
    have hnn : ∀ z : ℂ, 0 ≤ MG ^ 2 / (‖z‖ ^ 2 + h ^ 2) ^ b := fun z ↦ by positivity
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn), ← Complex.lintegral_comp_polarCoord_symm]
    simp only [smul_eq_mul, Complex.norm_polarCoord_symm]
    rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
    · have h_ang : ∀ r ∈ Ioi (0 : ℝ),
          ∫⁻ _ in Ioo (-Real.pi) Real.pi,
              ENNReal.ofReal r * ENNReal.ofReal (MG ^ 2 / (|r| ^ 2 + h ^ 2) ^ b) ∂volume =
            ENNReal.ofReal (2 * Real.pi * MG ^ 2) * ENNReal.ofReal (r / (r ^ 2 + h ^ 2) ^ b) := by
        intro r (hr : 0 < r)
        rw [setLIntegral_const, Real.volume_Ioo, sub_neg_eq_add, ← two_mul, abs_of_pos hr,
          ← ENNReal.ofReal_mul hr.le,
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ r * (MG ^ 2 / (r ^ 2 + h ^ 2) ^ b)),
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi * MG ^ 2)]
        congr 1
        ring
      rw [setLIntegral_congr_fun measurableSet_Ioi h_ang,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hr_nn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun r : ℝ ↦ r / (r ^ 2 + h ^ 2) ^ b := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
        positivity
      rw [← ofReal_integral_eq_lintegral_ofReal hr_int hr_nn]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    · exact ((ENNReal.measurable_ofReal.comp continuous_fst.measurable).mul
        (ENNReal.measurable_ofReal.comp (measurable_const.div
          (((continuous_fst.abs.measurable.pow_const 2).add measurable_const).pow_const
            b)))).aemeasurable
  have hint_z : Integrable (fun z : ℂ ↦ (Gc (Complex.arg z)) ^ 2 / (‖z‖ ^ 2 + h ^ 2) ^ b)
      volume := by
    refine hdom_z.mono' hmeas_z.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hGsq : Gc (Complex.arg z) ^ 2 ≤ MG ^ 2 := by
      rw [← sq_abs (Gc (Complex.arg z))]
      exact pow_le_pow_left₀ (abs_nonneg _) (hMG (Complex.arg z)) 2
    gcongr
  refine ⟨hint_z, ?_⟩
  rw [hint_z.integral_eq_integral_circleMap 0]
  have h_rad : EqOn
      (fun r : ℝ ↦ r • ∫ φ in (-Real.pi)..Real.pi,
        (Gc (Complex.arg (circleMap 0 r φ))) ^ 2 / (‖circleMap 0 r φ‖ ^ 2 + h ^ 2) ^ b)
      (fun r : ℝ ↦ (∫ φ in (-Real.pi)..Real.pi, |Gc φ| ^ (2 * (1 : ℝ))) *
        (r / (r ^ 2 + h ^ 2) ^ b))
      (Ioi 0) := by
    intro r (hr : 0 < r)
    dsimp only
    rw [smul_eq_mul,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
      integral_Ioc_eq_integral_Ioo]
    have h_ang_eq : EqOn
        (fun φ : ℝ ↦ (Gc (Complex.arg (circleMap 0 r φ))) ^ 2 / (‖circleMap 0 r φ‖ ^ 2 + h ^ 2) ^ b)
        (fun φ : ℝ ↦ ((r ^ 2 + h ^ 2) ^ b)⁻¹ * |Gc φ| ^ (2 * (1 : ℝ)))
        (Ioo (-Real.pi) Real.pi) := by
      intro φ hφ
      dsimp only
      have harg : Complex.arg (circleMap 0 r φ) = φ := by
        simpa [circleMap, Complex.exp_mul_I] using
          Complex.arg_mul_cos_add_sin_mul_I hr ⟨hφ.1, hφ.2.le⟩
      have hnorm : ‖circleMap 0 r φ‖ = r := by
        simp [norm_circleMap_zero, abs_of_pos hr]
      rw [harg, hnorm, div_eq_mul_inv, mul_comm, show (2 : ℝ) * 1 = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, sq_abs]
    rw [setIntegral_congr_fun measurableSet_Ioo h_ang_eq, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
      intervalIntegral.integral_const_mul]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi h_rad, integral_const_mul, hr_val,
    angularMeanPowerGain_eq_neg_pi_pi hper 1]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hb1 : b - 1 ≠ 0 := (sub_pos.mpr hb).ne'
  field_simp [hpi, hb1]

/-! ### Integrability, exact Campbell expectation, and `eq:MeanInterf` disproof -/

/-- Sample-path integrability of `pathLossKernel b h (azimuthArrayGain Gc) ⊤` under
`planarMarkedIntensity lam μβ` when `1 < b`, `h ≠ 0`, `Gc` is bounded measurable, and `μβ` has
finite first moment `E[max u 0] < ∞`. -/
theorem integrable_pathLossKernel_planarMarkedIntensity (lam : ℝ) {b h : ℝ}
    (hb : 1 < b) (hh : h ≠ 0) {μβ : Measure ℝ} [IsProbabilityMeasure μβ]
    (hint_β : Integrable (fun u : ℝ ↦ max u 0) μβ) {Gc : ℝ → ℝ} (hGc : Measurable Gc)
    (hper : Function.Periodic Gc (2 * Real.pi)) {MG : ℝ} (hMG : ∀ φ, |Gc φ| ≤ MG) :
    Integrable (pathLossKernel b h (azimuthArrayGain Gc) ⊤) (planarMarkedIntensity lam μβ) := by
  have hint_z := (integral_azimuthGain_sq_div_rpow hb hh hGc hper hMG).1
  have hprod : Integrable
      (fun p : ℂ × ℝ ↦ ((Gc (Complex.arg p.1)) ^ 2 / (‖p.1‖ ^ 2 + h ^ 2) ^ b) * max p.2 0)
      ((volume : Measure ℂ).prod μβ) :=
    hint_z.mul_prod hint_β
  rw [planarMarkedIntensity_def, Measure.prod_smul_left]
  have hsmul := hprod.smul_measure (c := ENNReal.ofReal lam) ENNReal.ofReal_ne_top
  refine hsmul.congr (ae_of_all _ fun p ↦ ?_)
  dsimp only
  simp only [pathLossKernel_def, le_top, ↓reduceIte, azimuthArrayGain_def]
  ring

/-- Integrability of aggregate UCA interference `losInterference` under `P` when `1 < b`, `h ≠ 0`,
`Gc` is bounded measurable `2π`-periodic, and `E[max u 0] < ∞`. -/
theorem integrable_losInterference_uca {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M_ppp : Ω → Measure (ℂ × ℝ)} (lam : ℝ) {b h : ℝ} (hb : 1 < b) (hh : h ≠ 0)
    {μβ : Measure ℝ} [IsProbabilityMeasure μβ] (hint_β : Integrable (fun u : ℝ ↦ max u 0) μβ)
    {Gc : ℝ → ℝ} (hGc : Measurable Gc) (hper : Function.Periodic Gc (2 * Real.pi))
    {MG : ℝ} (hMG : ∀ φ, |Gc φ| ≤ MG)
    (hP : IsPoissonRandomMeasure P M_ppp (planarMarkedIntensity lam μβ)) :
    Integrable (losInterference M_ppp b h (azimuthArrayGain Gc) ⊤) P := by
  have hint_k := integrable_pathLossKernel_planarMarkedIntensity lam hb hh hint_β hGc hper hMG
  have h_eq : losInterference M_ppp b h (azimuthArrayGain Gc) ⊤ =
      fun ω ↦ ∫ p, pathLossKernel b h (azimuthArrayGain Gc) ⊤ p ∂M_ppp ω := by
    ext ω
    simp only [losInterference_def, ProbabilityTheory.shotNoise_def]
  rw [h_eq]
  exact hP.integrable_integral (measurable_pathLossKernel (measurable_azimuthArrayGain hGc) ⊤)
    hint_k

/-- Exact mean aggregated LOS interference identity (`CF.tex:165`, `eq:MeanInterf` repaired)
derived from Campbell's first-moment theorem `IsPoissonRandomMeasure.integral_integral_eq`:
`𝔼[I] = (π λ / (b - 1)) · (h²)^{1 - b} · E[max β² 0] · Ḡ_c²`. -/
theorem expectation_losInterference_uca_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M_ppp : Ω → Measure (ℂ × ℝ)} {lam b h : ℝ} (hlam : 0 ≤ lam) (hb : 1 < b) (hh : h ≠ 0)
    {μβ : Measure ℝ} [IsProbabilityMeasure μβ] (hint_β : Integrable (fun u : ℝ ↦ max u 0) μβ)
    {Gc : ℝ → ℝ} (hGc : Measurable Gc) (hper : Function.Periodic Gc (2 * Real.pi))
    {MG : ℝ} (hMG : ∀ φ, |Gc φ| ≤ MG)
    (hP : IsPoissonRandomMeasure P M_ppp (planarMarkedIntensity lam μβ)) :
    ∫ ω, losInterference M_ppp b h (azimuthArrayGain Gc) ⊤ ω ∂P =
      meanLosInterferenceUCA lam b h (∫ u : ℝ, max u 0 ∂μβ) (angularMeanPowerGain Gc 1) := by
  have hint_k := integrable_pathLossKernel_planarMarkedIntensity lam hb hh hint_β hGc hper hMG
  have h_camp :
      ∫ ω, losInterference M_ppp b h (azimuthArrayGain Gc) ⊤ ω ∂P =
        ∫ p, pathLossKernel b h (azimuthArrayGain Gc) ⊤ p ∂planarMarkedIntensity lam μβ := by
    simp only [losInterference_def, ProbabilityTheory.shotNoise_def]
    exact hP.integral_integral_eq
      (measurable_pathLossKernel (measurable_azimuthArrayGain hGc) ⊤) hint_k
  rw [h_camp, planarMarkedIntensity_def, Measure.prod_smul_left, integral_smul_measure,
    ENNReal.toReal_ofReal hlam, smul_eq_mul]
  have heq : (fun p : ℂ × ℝ ↦ pathLossKernel b h (azimuthArrayGain Gc) ⊤ p) =
      fun p : ℂ × ℝ ↦ ((Gc (Complex.arg p.1)) ^ 2 / (‖p.1‖ ^ 2 + h ^ 2) ^ b) * max p.2 0 := by
    ext p
    simp only [pathLossKernel_def, le_top, ↓reduceIte, azimuthArrayGain_def]
    ring
  rw [heq,
    integral_prod_mul (f := fun z : ℂ ↦ (Gc (Complex.arg z)) ^ 2 / (‖z‖ ^ 2 + h ^ 2) ^ b)
      (g := fun u : ℝ ↦ max u 0),
    (integral_azimuthGain_sq_div_rpow hb hh hGc hper hMG).2, meanLosInterferenceUCA_def]
  ring

/-- The paper's literal `eq:MeanInterf` (`Content/CF.tex:165`):
`(π λ α² / (α - 1)) · (h²)^{1 - b} · β̄² · Ḡ_c²`. -/
def meanLosInterferenceUCAPaper (lam α b h βMean GcMeanSq : ℝ) : ℝ :=
  Real.pi * lam * α ^ 2 / (α - 1) * (h ^ 2) ^ (1 - b) * βMean * GcMeanSq

theorem meanLosInterferenceUCAPaper_def (lam α b h βMean GcMeanSq : ℝ) :
    meanLosInterferenceUCAPaper lam α b h βMean GcMeanSq =
      Real.pi * lam * α ^ 2 / (α - 1) * (h ^ 2) ^ (1 - b) * βMean * GcMeanSq := by
  rfl

/-- Erratum (`Content/CF.tex:165`, `eq:MeanInterf`): with `α = b⁻¹ ∈ (0, 1)`, `α - 1 < 0`, so the
paper's `eq:MeanInterf` formula is strictly negative for all positive parameters, whereas both the
repaired formula `meanLosInterferenceUCA` and the actual PPP expectation `𝔼[I]` are strictly
positive. -/
theorem erratum_meanInterf_neg_and_false {lam b h βMean GcMeanSq : ℝ} (hlam : 0 < lam)
    (hb : 1 < b) (hh : h ≠ 0) (hβ : 0 < βMean) (hG : 0 < GcMeanSq) :
    meanLosInterferenceUCAPaper lam b⁻¹ b h βMean GcMeanSq < 0 ∧
      0 < meanLosInterferenceUCA lam b h βMean GcMeanSq := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hα0 : 0 < b⁻¹ := inv_pos.mpr hb0
  have hα1 : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb
  have hneg_den : b⁻¹ - 1 < 0 := sub_neg.mpr hα1
  have hpow_pos : 0 < (h ^ 2) ^ (1 - b) := Real.rpow_pos_of_pos (sq_pos_of_ne_zero hh) _
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hnum_pos : 0 < Real.pi * lam * (b⁻¹) ^ 2 := by positivity
  have hfrac_neg : Real.pi * lam * (b⁻¹) ^ 2 / (b⁻¹ - 1) < 0 :=
    div_neg_of_pos_of_neg hnum_pos hneg_den
  refine ⟨?_, meanLosInterferenceUCA_pos hlam hb hh hβ hG⟩
  rw [meanLosInterferenceUCAPaper_def]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hfrac_neg hpow_pos) hβ)
    hG

/-- Concrete non-vacuous PRM witness refuting `eq:MeanInterf` (`CF.tex:165`): on the planar Poisson
point process with `lam = 1`, `b = 2`, `h = 1`, `μβ = Measure.dirac 1`, and `Gc ≡ 1`, the paper's
formula is `< 0` while `0 < ∫ ω, I ω ∂P` and the repaired formula equals `∫ ω, I ω ∂P = π`. -/
theorem erratum_meanInterf_witness :
    let Λ := planarMarkedIntensity 1 (Measure.dirac (1 : ℝ))
    let _ : SigmaFinite Λ := sigmaFinite_planarMarkedIntensity 1 (Measure.dirac (1 : ℝ))
    let P := Λ.poissonLaw
    let I := losInterference id 2 1 (azimuthArrayGain (fun _ ↦ 1)) ⊤
    meanLosInterferenceUCAPaper 1 (1 / 2) 2 1 1 1 < 0 ∧
      0 < ∫ ω, I ω ∂P ∧
      ∫ ω, I ω ∂P = meanLosInterferenceUCA 1 2 1 1 1 ∧
      meanLosInterferenceUCAPaper 1 (1 / 2) 2 1 1 1 ≠ ∫ ω, I ω ∂P := by
  let Λ := planarMarkedIntensity 1 (Measure.dirac (1 : ℝ))
  let _ : SigmaFinite Λ := sigmaFinite_planarMarkedIntensity 1 (Measure.dirac (1 : ℝ))
  let P := Λ.poissonLaw
  let I := losInterference id 2 1 (azimuthArrayGain (fun _ ↦ 1)) ⊤
  have hP : IsPoissonRandomMeasure P id Λ := isPoissonRandomMeasure_poissonLaw Λ
  have hint_β : Integrable (fun u : ℝ ↦ max u 0) (Measure.dirac (1 : ℝ)) :=
    integrable_dirac (by simp)
  have h_beta_val : (∫ u : ℝ, max u 0 ∂Measure.dirac (1 : ℝ)) = 1 := by
    simp [integral_dirac]
  have h_gain_val : angularMeanPowerGain (fun _ ↦ (1 : ℝ)) 1 = 1 := by
    rw [angularMeanPowerGain_def]
    simp only [abs_one, Real.one_rpow, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      mul_one]
    exact div_self (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have h_exp : ∫ ω, I ω ∂P = meanLosInterferenceUCA 1 2 1 1 1 := by
    have h := expectation_losInterference_uca_eq zero_le_one (by norm_num : (1 : ℝ) < 2) one_ne_zero
      hint_β (Gc := fun _ ↦ (1 : ℝ)) measurable_const (fun _ ↦ rfl) (MG := 1) (fun _ ↦ by simp)
      hP
    rwa [h_beta_val, h_gain_val] at h
  obtain ⟨h_neg, h_pos⟩ := erratum_meanInterf_neg_and_false zero_lt_one (by norm_num : (1 : ℝ) < 2)
    one_ne_zero zero_lt_one zero_lt_one
  have h_neg' : meanLosInterferenceUCAPaper 1 (1 / 2) 2 1 1 1 < 0 := by
    simpa [one_div] using h_neg
  have h_pos' : 0 < ∫ ω, I ω ∂P := h_exp.symm ▸ h_pos
  exact ⟨h_neg', h_pos', h_exp, (h_neg'.trans h_pos').ne⟩

/-! ### Received target user signal power (`eq:UserPower`) and service probability -/

/-- Received useful signal power `P_rx = |β₀|² / (R₀² + h²)^b` (`CF.tex:169`, `eq:UserPower`)
when the array points at the user with normalized gain `G_c(φ₀) = 1`. -/
def receivedUserPower (β₀Sq R₀ h b : ℝ) : ℝ :=
  β₀Sq / (R₀ ^ 2 + h ^ 2) ^ b

theorem receivedUserPower_def (β₀Sq R₀ h b : ℝ) :
    receivedUserPower β₀Sq R₀ h b = β₀Sq / (R₀ ^ 2 + h ^ 2) ^ b := by
  rfl

theorem receivedUserPower_nonneg {β₀Sq : ℝ} (hβ : 0 ≤ β₀Sq) (R₀ h b : ℝ) :
    0 ≤ receivedUserPower β₀Sq R₀ h b := by
  rw [receivedUserPower_def]
  exact div_nonneg hβ (Real.rpow_nonneg (by positivity) _)

/-- Received user signal power decreases as AP height `h ≥ 0` increases (`CF.tex:169`). -/
theorem receivedUserPower_antitone_h {β₀Sq : ℝ} (hβ : 0 ≤ β₀Sq) (R₀ : ℝ) {b : ℝ} (hb : 0 < b)
    {h₁ h₂ : ℝ} (hh₁ : 0 ≤ h₁) (hh : h₁ ≤ h₂) (hpos : 0 < R₀ ^ 2 + h₁ ^ 2) :
    receivedUserPower β₀Sq R₀ h₂ b ≤ receivedUserPower β₀Sq R₀ h₁ b := by
  rw [receivedUserPower_def, receivedUserPower_def]
  have hden : (R₀ ^ 2 + h₁ ^ 2) ^ b ≤ (R₀ ^ 2 + h₂ ^ 2) ^ b :=
    Real.rpow_le_rpow hpos.le (by gcongr) hb.le
  exact div_le_div_of_nonneg_left hβ (Real.rpow_pos_of_pos hpos b) hden

/-- With normalized target gain `G₀² = 1`, `serviceProb P I β₀Sq 1 T R₀ h b` is the probability
that aggregate interference falls below `receivedUserPower β₀Sq R₀ h b / T` (`CF.tex:167–169`). -/
theorem serviceProb_eq_receivedUserPower {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (I : Ω → ℝ) (β₀Sq T R₀ h b : ℝ) :
    serviceProb P I β₀Sq 1 T R₀ h b =
      P.real {ω | I ω < receivedUserPower β₀Sq R₀ h b / T} := by
  rw [serviceProb_def, receivedUserPower_def, mul_one, div_div, mul_comm T _]

end Papers.arxiv_2202_10363

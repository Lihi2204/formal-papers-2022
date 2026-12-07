module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruy Coimbra Charão and Ryo Ikehata, "Asymptotic profile of L^2-norm of solutions for wave
equations with critical log-damping", arXiv:2209.10154 (v2), https://arxiv.org/abs/2209.10154.
Original paper copyright (c) 2022 Ruy Coimbra Charão and Ryo Ikehata, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2209_10154.SubcriticalProfile

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Asymptotic Profile in the Supercritical Case (`μ > 2`)

This module formalizes the supercritical (effective damping) profile analysis (`μ > 2`) for the
log-damped wave equation `u_tt - Δu + μ log(I + (-Δ)^{1/2}) u_t = 0`:

1. `nuDiffProfile`: the double-diffusive spectral leading profile `ν(t, ξ)` supported on
   `‖ξ‖ < δ = dampingThreshold μ`.
2. Chill--Haraux decomposition (`chillHarauxE1`--`chillHarauxE6`) and **Lemma 3.2**
   (`lemma32_lowFreq_error`): `L²(|ξ| ≤ δ₁)` error estimate `O((‖u₀‖₁ + ‖u₁‖_{1,1}) t^{-n/2})`.
3. Middle-frequency exponential decay on `δ₁ ≤ |ξ| ≤ δ` for both the Fourier solution
   (`middleFreq_wave_decay`) and the diffusive profile (`middleFreq_nuDiff_decay`).
4. **Lemma 3.3** (`lemma33_highFreq_decay`): high-frequency `L²(|ξ| ≥ δ)` exponential decay
   `O((‖u₀‖₁ + ‖u₁‖₁) exp(-α t))`.
5. **Theorem 1.3** (`theorem_1_3_supercritical_profile`): combined low- and high-frequency `L²`
   profile theorem on `{|ξ| ≤ δ}` and `{|ξ| ≥ δ}`.

## Main declarations

- `Papers.arxiv_2209_10154.nuDiffProfile`, `Papers.arxiv_2209_10154.nuDiffProfile_def`,
  `Papers.arxiv_2209_10154.nuDiffProfile_eq_of_lt`,
  `Papers.arxiv_2209_10154.nuDiffProfile_eq_odeSol1_of_lt`,
  `Papers.arxiv_2209_10154.nuDiffProfile_eq_zero_of_le`,
  `Papers.arxiv_2209_10154.measurable_nuDiffProfile`,
  `Papers.arxiv_2209_10154.norm_nuDiffProfile_le`,
  `Papers.arxiv_2209_10154.memLp_nuDiffProfile`.
- `Papers.arxiv_2209_10154.chillHarauxE1`, `Papers.arxiv_2209_10154.chillHarauxE2`,
  `Papers.arxiv_2209_10154.chillHarauxE3`, `Papers.arxiv_2209_10154.chillHarauxE4`,
  `Papers.arxiv_2209_10154.chillHarauxE5`, `Papers.arxiv_2209_10154.chillHarauxE6`,
  `Papers.arxiv_2209_10154.ode_diffusive_sub_eq_chillHaraux`.
- `Papers.arxiv_2209_10154.lemma32_lowFreq_error`,
  `Papers.arxiv_2209_10154.supercritical_lowFreq_package`,
  `Papers.arxiv_2209_10154.middleFreq_wave_decay`,
  `Papers.arxiv_2209_10154.middleFreq_nuDiff_decay`,
  `Papers.arxiv_2209_10154.lemma33_highFreq_decay`,
  `Papers.arxiv_2209_10154.theorem_1_3_supercritical_profile`.

## Source correspondence

From `arXiv:2209.10154v2` (`main.tex`):
- Section 1 & Section 3: `nuDiffProfile`.
- Section 3: `chillHarauxE1`--`E6`,
  `ode_diffusive_sub_eq_chillHaraux`.
- Section 3 (`\label{lem4.1}`, Lemma 3.2): `lemma32_lowFreq_error`.
- Section 3: `middleFreq_wave_decay`,
  `middleFreq_nuDiff_decay`.
- Section 3 (`\label{lem4.2}`, Lemma 3.3): `lemma33_highFreq_decay`.
- Section 1 & Section 3 (`\label{theorem-3}`, Theorem 1.3): `theorem_1_3_supercritical_profile`.

## Formalization Notes

None (uses the repaired constant orientation from `SpectralRoots.lemma31_root_bounds`).
-/

public section

noncomputable section

namespace Papers.arxiv_2209_10154

open MeasureTheory Filter Set Metric
open scoped Topology ENNReal Real BesselPotentialSpace

/-! ### Double-Diffusive Leading Profile `ν(t, ξ)` for `μ > 2` -/

/-- Supercritical double-diffusive spectral profile (`μ > 2`):
`ν(t, ξ) = (exp(λ₊ t) - exp(λ₋ t)) / √(μ² log²(1+r) - 4 r²) * P₁` for `0 < ‖ξ‖ < δ`,
`t * P₁` at `ξ = 0`, and `0` for `‖ξ‖ ≥ δ`, where `δ = dampingThreshold μ`. -/
def nuDiffProfile {n : ℕ} (μ t : ℝ) (P₁ : ℂ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  let r := ‖ξ‖
  let δ := dampingThreshold μ
  if r = 0 then (t : ℂ) * P₁
  else if r < δ then
    (((Real.exp (charRootPlus μ r * t) - Real.exp (charRootMinus μ r * t)) /
        Real.sqrt (μ ^ 2 * (Real.log (1 + r)) ^ 2 - 4 * r ^ 2) : ℝ) : ℂ) * P₁
  else 0

theorem nuDiffProfile_def {n : ℕ} (μ t : ℝ) (P₁ : ℂ) (ξ : EuclideanSpace ℝ (Fin n)) :
    nuDiffProfile μ t P₁ ξ =
      if ‖ξ‖ = 0 then (t : ℂ) * P₁
      else if ‖ξ‖ < dampingThreshold μ then
        (((Real.exp (charRootPlus μ ‖ξ‖ * t) - Real.exp (charRootMinus μ ‖ξ‖ * t)) /
            Real.sqrt (μ ^ 2 * (Real.log (1 + ‖ξ‖)) ^ 2 - 4 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * P₁
      else 0 := by
  rfl

/-- Explicit expression for `nuDiffProfile` in terms of `λ₊ - λ₋` on `0 < ‖ξ‖ < δ`. -/
theorem nuDiffProfile_eq_of_lt {n : ℕ} (μ t : ℝ) (P₁ : ℂ) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ0 : 0 < ‖ξ‖) (hξδ : ‖ξ‖ < dampingThreshold μ) :
    nuDiffProfile μ t P₁ ξ =
      (((Real.exp (charRootPlus μ ‖ξ‖ * t) - Real.exp (charRootMinus μ ‖ξ‖ * t)) /
          (charRootPlus μ ‖ξ‖ - charRootMinus μ ‖ξ‖) : ℝ) : ℂ) * P₁ := by
  rw [nuDiffProfile_def]
  simp only [hξ0.ne', hξδ, ite_false, ite_true, charRootPlus_sub_charRootMinus, charDiscrim_def]

/-- For `μ > 2` and `‖ξ‖ < dampingThreshold μ`, `nuDiffProfile μ t P₁ ξ` coincides with
`(odeSol1 μ ‖ξ‖ t : ℂ) * P₁`. -/
theorem nuDiffProfile_eq_odeSol1_of_lt {n : ℕ} {μ : ℝ} (hμ : 2 < μ) (t : ℝ) (P₁ : ℂ)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξδ : ‖ξ‖ < dampingThreshold μ) :
    nuDiffProfile μ t P₁ ξ = (odeSol1 μ ‖ξ‖ t : ℂ) * P₁ := by
  rcases eq_or_lt_of_le (norm_nonneg ξ) with h0 | hpos
  · rw [nuDiffProfile_def]; simp [← h0, odeSol1_def]
  · rw [nuDiffProfile_eq_of_lt μ t P₁ hpos hξδ]
    have hdiff : 2 * ‖ξ‖ < μ * Real.log (1 + ‖ξ‖) := by
      linarith [mu_log_sub_two_mul_pos hμ hpos hξδ]
    rw [odeSol1_eq_diffusive hpos hdiff]

/-- Outside the open ball `{ξ | ‖ξ‖ < dampingThreshold μ}`, `nuDiffProfile μ t P₁ ξ = 0`. -/
theorem nuDiffProfile_eq_zero_of_le {n : ℕ} {μ : ℝ} (hμ : 2 < μ) (t : ℝ) (P₁ : ℂ)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξδ : dampingThreshold μ ≤ ‖ξ‖) :
    nuDiffProfile μ t P₁ ξ = 0 := by
  have hpos : 0 < ‖ξ‖ := (dampingThreshold_pos hμ).trans_le hξδ
  rw [nuDiffProfile_def]
  simp [hpos.ne', not_lt_of_ge hξδ]

/-- Measurability of `nuDiffProfile μ t P₁`. -/
theorem measurable_nuDiffProfile {n : ℕ} (μ t : ℝ) (P₁ : ℂ) :
    Measurable (nuDiffProfile μ t P₁ : EuclideanSpace ℝ (Fin n) → ℂ) := by
  have hm_norm : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖) :=
    continuous_norm.measurable
  have hlog : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ Real.log (1 + ‖ξ‖)) :=
    Real.measurable_log.comp (measurable_const.add hm_norm)
  have hdisc : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      μ ^ 2 * (Real.log (1 + ‖ξ‖)) ^ 2 - 4 * ‖ξ‖ ^ 2) :=
    (measurable_const.mul (hlog.pow_const 2)).sub (measurable_const.mul (hm_norm.pow_const 2))
  have hlplus : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ charRootPlus μ ‖ξ‖) := by
    simp only [charRootPlus_def, charDiscrim_def]
    exact ((measurable_const.mul hlog).add
      (Real.continuous_sqrt.measurable.comp hdisc)).div_const 2
  have hlminus : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ charRootMinus μ ‖ξ‖) := by
    simp only [charRootMinus_def, charDiscrim_def]
    exact ((measurable_const.mul hlog).sub
      (Real.continuous_sqrt.measurable.comp hdisc)).div_const 2
  have hbranch : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (((Real.exp (charRootPlus μ ‖ξ‖ * t) - Real.exp (charRootMinus μ ‖ξ‖ * t)) /
          Real.sqrt (μ ^ 2 * (Real.log (1 + ‖ξ‖)) ^ 2 - 4 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * P₁) :=
    (Complex.continuous_ofReal.measurable.comp
      (((Real.measurable_exp.comp (hlplus.mul_const t)).sub
        (Real.measurable_exp.comp (hlminus.mul_const t))).div
        (Real.continuous_sqrt.measurable.comp hdisc))).mul_const P₁
  have hfun : (nuDiffProfile μ t P₁ : EuclideanSpace ℝ (Fin n) → ℂ) =
      fun ξ ↦ if ‖ξ‖ = 0 then (t : ℂ) * P₁ else
        if ‖ξ‖ < dampingThreshold μ then
          (((Real.exp (charRootPlus μ ‖ξ‖ * t) - Real.exp (charRootMinus μ ‖ξ‖ * t)) /
              Real.sqrt (μ ^ 2 * (Real.log (1 + ‖ξ‖)) ^ 2 - 4 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * P₁
        else 0 := by
    ext ξ; rw [nuDiffProfile_def]
  rw [hfun]
  exact Measurable.ite (measurableSet_eq_fun hm_norm measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt hm_norm measurable_const) hbranch measurable_const)

/-- Global pointwise bound `‖nuDiffProfile μ t P₁ ξ‖ ≤ t * ‖P₁‖` for `μ > 2` and `t ≥ 0`. -/
theorem norm_nuDiffProfile_le {n : ℕ} {μ t : ℝ} (hμ : 2 < μ) (ht : 0 ≤ t) (P₁ : ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖nuDiffProfile μ t P₁ ξ‖ ≤ t * ‖P₁‖ := by
  by_cases hlt : ‖ξ‖ < dampingThreshold μ
  · rw [nuDiffProfile_eq_odeSol1_of_lt hμ t P₁ hlt, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_odeSol1_le (by linarith) (norm_nonneg ξ) ht)
      (norm_nonneg P₁)
  · rw [nuDiffProfile_eq_zero_of_le hμ t P₁ (not_lt.mp hlt), norm_zero]
    positivity

/-- For `n ≥ 1`, `μ > 2`, and `t ≥ 0`, `nuDiffProfile μ t P₁` is in `L²(ℝⁿ; ℂ)`. -/
theorem memLp_nuDiffProfile {n : ℕ} {μ t : ℝ} (hμ : 2 < μ) (ht : 0 ≤ t) (P₁ : ℂ) :
    MemLp (nuDiffProfile μ t P₁ : EuclideanSpace ℝ (Fin n) → ℂ) 2 volume := by
  let E := EuclideanSpace ℝ (Fin n)
  let δ := dampingThreshold μ
  have hint_ball : IntegrableOn (fun ξ : E ↦ ‖nuDiffProfile μ t P₁ ξ‖ ^ 2)
      (Metric.closedBall 0 δ) := by
    refine (integrableOn_const (C := (t * ‖P₁‖) ^ 2)
      (hs := (isCompact_closedBall (0 : E) δ).measure_lt_top.ne)).mono'
      (((measurable_nuDiffProfile μ t P₁).aestronglyMeasurable.norm.pow 2).restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with ξ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_nuDiffProfile_le hμ ht P₁ ξ) 2
  have hint_ext : IntegrableOn (fun ξ : E ↦ ‖nuDiffProfile μ t P₁ ξ‖ ^ 2) {ξ | δ ≤ ‖ξ‖} := by
    refine (integrableOn_zero : IntegrableOn (fun _ : E ↦ (0 : ℝ)) {ξ | δ ≤ ‖ξ‖}).congr_fun
      (fun ξ (hξ : δ ≤ ‖ξ‖) ↦ ?_) (measurableSet_le measurable_const continuous_norm.measurable)
    simp [nuDiffProfile_eq_zero_of_le hμ t P₁ hξ]
  exact (memLp_two_iff_integrable_sq_norm
    (measurable_nuDiffProfile μ t P₁).aestronglyMeasurable).mpr
    (integrable_of_closedBall_union_exterior hint_ball hint_ext)

/-! ### Chill--Haraux Decomposition on `0 < ‖ξ‖ < δ` (`μ > 2`) -/

/-- First Chill--Haraux remainder term `E₁(t, r, rem) = exp(λ₊ t) / (λ₊ - λ₋) * rem`. -/
def chillHarauxE1 (μ r t : ℝ) (rem : ℂ) : ℂ :=
  ((Real.exp (-t * (r ^ 2 + (charRootPlus μ r) ^ 2) / (μ * Real.log (1 + r))) /
      (charRootPlus μ r - charRootMinus μ r) : ℝ) : ℂ) * rem

/-- Second Chill--Haraux remainder term `E₂(t, r, w₀) = exp(-t r² / (μ log(1+r))) * w₀`. -/
def chillHarauxE2 (μ r t : ℝ) (w₀ : ℂ) : ℂ :=
  ((Real.exp (-t * r ^ 2 / (μ * Real.log (1 + r))) : ℝ) : ℂ) * w₀

/-- Third Chill--Haraux remainder term
`E₃(t, r, w₀) = exp(-t r² / (μ log(1+r))) * (λ₊ / (λ₋ - λ₊)) * w₀`. -/
def chillHarauxE3 (μ r t : ℝ) (w₀ : ℂ) : ℂ :=
  ((Real.exp (-t * r ^ 2 / (μ * Real.log (1 + r))) *
      (charRootPlus μ r / (charRootMinus μ r - charRootPlus μ r)) : ℝ) : ℂ) * w₀

/-- Fourth Chill--Haraux remainder term
`E₄(t, r, w₀) = exp(-t r² / (μ log(1+r))) * (λ₋ (1 - exp(-t λ₊² / (μ log(1+r)))) / (λ₊ - λ₋)) * w₀`.
-/
def chillHarauxE4 (μ r t : ℝ) (w₀ : ℂ) : ℂ :=
  ((Real.exp (-t * r ^ 2 / (μ * Real.log (1 + r))) *
      (charRootMinus μ r * (1 - Real.exp (-t * (charRootPlus μ r) ^ 2 / (μ * Real.log (1 + r)))) /
        (charRootPlus μ r - charRootMinus μ r)) : ℝ) : ℂ) * w₀

/-- Fifth Chill--Haraux remainder term
`E₅(t, r, w₀) = exp(λ₋ t) * (λ₊ / (λ₊ - λ₋)) * w₀`. -/
def chillHarauxE5 (μ r t : ℝ) (w₀ : ℂ) : ℂ :=
  ((Real.exp (-t * (r ^ 2 + (charRootMinus μ r) ^ 2) / (μ * Real.log (1 + r))) *
      (charRootPlus μ r / (charRootPlus μ r - charRootMinus μ r)) : ℝ) : ℂ) * w₀

/-- Sixth Chill--Haraux remainder term `E₆(t, r, rem) = -exp(λ₋ t) / (λ₊ - λ₋) * rem`. -/
def chillHarauxE6 (μ r t : ℝ) (rem : ℂ) : ℂ :=
  -((Real.exp (-t * (r ^ 2 + (charRootMinus μ r) ^ 2) / (μ * Real.log (1 + r))) /
      (charRootPlus μ r - charRootMinus μ r) : ℝ) : ℂ) * rem

private lemma exp_chillHaraux_plus {μ r t : ℝ} (hμ : 0 < μ) (hr : 0 < r)
    (hD : 0 ≤ charDiscrim μ r) :
    Real.exp (-t * (r ^ 2 + (charRootPlus μ r) ^ 2) / (μ * Real.log (1 + r))) =
      Real.exp (charRootPlus μ r * t) := by
  have hlog_ne : Real.log (1 + r) ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hμ_ne : μ ≠ 0 := hμ.ne'
  have hsq : r ^ 2 + (charRootPlus μ r) ^ 2 = -(μ * Real.log (1 + r)) * charRootPlus μ r := by
    have h := charRootPlus_sq_add_sq_eq hD
    linarith
  congr 1
  rw [hsq]
  field_simp

private lemma exp_chillHaraux_minus {μ r t : ℝ} (hμ : 0 < μ) (hr : 0 < r)
    (hD : 0 ≤ charDiscrim μ r) :
    Real.exp (-t * (r ^ 2 + (charRootMinus μ r) ^ 2) / (μ * Real.log (1 + r))) =
      Real.exp (charRootMinus μ r * t) := by
  have hlog_ne : Real.log (1 + r) ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hμ_ne : μ ≠ 0 := hμ.ne'
  have hsq : r ^ 2 + (charRootMinus μ r) ^ 2 = -(μ * Real.log (1 + r)) * charRootMinus μ r := by
    have h := charRootMinus_sq_add_sq_eq hD
    linarith
  congr 1
  rw [hsq]
  field_simp

private lemma exp_chillHaraux_prod {μ r t : ℝ} (hμ : 0 < μ) (hr : 0 < r)
    (hD : 0 ≤ charDiscrim μ r) :
    Real.exp (-t * r ^ 2 / (μ * Real.log (1 + r))) *
        Real.exp (-t * (charRootPlus μ r) ^ 2 / (μ * Real.log (1 + r))) =
      Real.exp (charRootPlus μ r * t) := by
  rw [← Real.exp_add, ← exp_chillHaraux_plus hμ hr hD]
  congr 1; ring

/-- Exact Chill--Haraux decomposition identity for `μ > 2`, `0 < r < δ`, and `w₁ = P₁ + rem`:
`w(t) - ν(t) = E₁ + E₂ + E₃ + E₄ + E₅ + E₆`. -/
theorem ode_diffusive_sub_eq_chillHaraux {μ r t : ℝ} (hμ : 2 < μ) (hr0 : 0 < r)
    (hrδ : r < dampingThreshold μ) (w₀ P₁ rem : ℂ) :
    ((odeSol0 μ r t : ℂ) * w₀ + (odeSol1 μ r t : ℂ) * (P₁ + rem)) -
        (odeSol1 μ r t : ℂ) * P₁ =
      chillHarauxE1 μ r t rem + chillHarauxE2 μ r t w₀ + chillHarauxE3 μ r t w₀ +
        chillHarauxE4 μ r t w₀ + chillHarauxE5 μ r t w₀ + chillHarauxE6 μ r t rem := by
  have hdiff : 2 * r < μ * Real.log (1 + r) := by
    linarith [mu_log_sub_two_mul_pos hμ hr0 hrδ]
  have hD : 0 < charDiscrim μ r := charDiscrim_pos_of_lt_threshold hμ hr0 hrδ
  have hdiff_ne : charRootPlus μ r - charRootMinus μ r ≠ 0 := by
    rw [charRootPlus_sub_charRootMinus]; exact (Real.sqrt_pos.mpr hD).ne'
  rw [odeSol0_eq_diffusive hr0 hdiff, odeSol1_eq_diffusive hr0 hdiff]
  simp only [chillHarauxE1, chillHarauxE2, chillHarauxE3, chillHarauxE4, chillHarauxE5,
    chillHarauxE6, exp_chillHaraux_plus (by linarith : 0 < μ) hr0 hD.le,
    exp_chillHaraux_minus (by linarith : 0 < μ) hr0 hD.le]
  set E₀ := Real.exp (-t * r ^ 2 / (μ * Real.log (1 + r)))
  set E₁ := Real.exp (-t * (charRootPlus μ r) ^ 2 / (μ * Real.log (1 + r)))
  have hprod : E₀ * E₁ = Real.exp (charRootPlus μ r * t) :=
    exp_chillHaraux_prod (by linarith : 0 < μ) hr0 hD.le
  set lp := charRootPlus μ r
  set lm := charRootMinus μ r
  have hE234 : E₀ + E₀ * (lp / (lm - lp)) + E₀ * (lm * (1 - E₁) / (lp - lm)) =
      -(lm * Real.exp (lp * t)) / (lp - lm) := by
    have hml : lm - lp = -(lp - lm) := by ring
    rw [hml]
    calc
      E₀ + E₀ * (lp / -(lp - lm)) + E₀ * (lm * (1 - E₁) / (lp - lm)) =
          E₀ * ((lp - lm) - lp + lm - lm * E₁) / (lp - lm) := by field_simp; ring
      _ = -(lm * (E₀ * E₁)) / (lp - lm) := by ring
      _ = -(lm * Real.exp (lp * t)) / (lp - lm) := by rw [hprod]
  have hre_E : (E₀ : ℂ) * w₀ + ((E₀ * (lp / (lm - lp)) : ℝ) : ℂ) * w₀ +
      ((E₀ * (lm * (1 - E₁) / (lp - lm)) : ℝ) : ℂ) * w₀ =
      ((-(lm * Real.exp (lp * t)) / (lp - lm) : ℝ) : ℂ) * w₀ := by
    rw [← add_mul, ← add_mul, ← Complex.ofReal_add, ← Complex.ofReal_add, hE234]
  have hre_w0 : ((lp * Real.exp (lm * t) - lm * Real.exp (lp * t)) / (lp - lm) : ℝ) =
      -(lm * Real.exp (lp * t)) / (lp - lm) + Real.exp (lm * t) * (lp / (lp - lm)) := by
    ring
  have hre_rem : ((Real.exp (lp * t) - Real.exp (lm * t)) / (lp - lm) : ℝ) =
      Real.exp (lp * t) / (lp - lm) + -(Real.exp (lm * t) / (lp - lm)) := by
    ring
  rw [hre_w0, hre_rem, Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_neg]
  calc
    (((-(lm * Real.exp (lp * t)) / (lp - lm) : ℝ) : ℂ) +
          ((Real.exp (lm * t) * (lp / (lp - lm)) : ℝ) : ℂ)) * w₀ +
        (((Real.exp (lp * t) / (lp - lm) : ℝ) : ℂ) +
          -((Real.exp (lm * t) / (lp - lm) : ℝ) : ℂ)) * (P₁ + rem) -
        (((Real.exp (lp * t) / (lp - lm) : ℝ) : ℂ) +
          -((Real.exp (lm * t) / (lp - lm) : ℝ) : ℂ)) * P₁ =
        ((Real.exp (lp * t) / (lp - lm) : ℝ) : ℂ) * rem +
          (((-(lm * Real.exp (lp * t)) / (lp - lm) : ℝ) : ℂ) * w₀) +
          ((Real.exp (lm * t) * (lp / (lp - lm)) : ℝ) : ℂ) * w₀ +
          -((Real.exp (lm * t) / (lp - lm) : ℝ) : ℂ) * rem := by ring
    _ = _ := by rw [← hre_E]; ring

/-! ### Low-Frequency Remainder Estimate on `{‖ξ‖ ≤ δ₁}` (`Lemma 3.2`) -/

private lemma div_log_one_add_le_one_add {r δ₁ : ℝ} (hr0 : 0 < r) (hrδ : r ≤ δ₁) :
    r / Real.log (1 + r) ≤ 1 + δ₁ := by
  have hlog_pos : 0 < Real.log (1 + r) := Real.log_pos (by linarith)
  have h1 := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + r)
  have hinv : 1 - (1 + r)⁻¹ = r / (1 + r) := by
    have hne : 1 + r ≠ 0 := by linarith
    field_simp; ring
  rw [hinv, div_le_iff₀ (by linarith : 0 < 1 + r)] at h1
  rw [div_le_iff₀ hlog_pos]
  calc
    r ≤ Real.log (1 + r) * (1 + r) := h1
    _ ≤ Real.log (1 + r) * (1 + δ₁) :=
      mul_le_mul_of_nonneg_left (by linarith) hlog_pos.le
    _ = (1 + δ₁) * Real.log (1 + r) := mul_comm _ _

private lemma r_div_mu_le_sq_div {μ r : ℝ} (hμ : 0 < μ) (hr : 0 < r) :
    r / μ ≤ r ^ 2 / (μ * Real.log (1 + r)) := by
  have hlog_pos : 0 < Real.log (1 + r) := Real.log_pos (by linarith)
  have hlog_le : Real.log (1 + r) ≤ r := log_one_add_le_self hr.le
  rw [div_le_div_iff₀ hμ (mul_pos hμ hlog_pos)]
  calc
    r * (μ * Real.log (1 + r)) = μ * r * Real.log (1 + r) := by ring
    _ ≤ μ * r * r := mul_le_mul_of_nonneg_left hlog_le (by positivity)
    _ = r ^ 2 * μ := by ring

private lemma chillHaraux_ae_bound {n : ℕ} {μ δ₁ c d : ℝ} (hμ : 2 < μ) (hδ₁ : 0 < δ₁)
    (hc : 0 < c) (hd : 0 < d)
    (hbounds : ∀ r ∈ Set.Icc 0 δ₁,
      (c * Real.log (1 + r) ≤ charRootPlus μ r - charRootMinus μ r ∧
        charRootPlus μ r - charRootMinus μ r ≤ d * Real.log (1 + r)) ∧
      (-d * r ≤ charRootPlus μ r ∧ charRootPlus μ r ≤ -c * r) ∧
      (-d * Real.log (1 + r) ≤ charRootMinus μ r ∧
        charRootMinus μ r ≤ -c * Real.log (1 + r)))
    {t : ℝ} (ht : 0 ≤ t)
    {w₀ rem : EuclideanSpace ℝ (Fin n) → ℂ} {D₀ D₁ : ℝ}
    (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁)
    (hw₀ : ∀ ξ, ‖w₀ ξ‖ ≤ D₀) (hrem : ∀ ξ, ‖rem ξ‖ ≤ D₁ * ‖ξ‖) :
    let a_e := min c (1 / μ)
    let K := max (2 * (1 + δ₁) / c) (1 + d * (2 + δ₁) / c + d / c)
    ∀ ξ : EuclideanSpace ℝ (Fin n), 0 < ‖ξ‖ → ‖ξ‖ ≤ δ₁ →
      ‖chillHarauxE1 μ ‖ξ‖ t (rem ξ) + chillHarauxE2 μ ‖ξ‖ t (w₀ ξ) +
          chillHarauxE3 μ ‖ξ‖ t (w₀ ξ) + chillHarauxE4 μ ‖ξ‖ t (w₀ ξ) +
          chillHarauxE5 μ ‖ξ‖ t (w₀ ξ) + chillHarauxE6 μ ‖ξ‖ t (rem ξ)‖ ≤
        K * (D₁ + D₀) * (Real.exp (-a_e * t * ‖ξ‖) + (1 + ‖ξ‖) ^ (-c * t)) := by
  intro a_e K ξ hr0 hrδ
  set r := ‖ξ‖
  have hbd := hbounds r ⟨hr0.le, hrδ⟩
  have hc_log : c * Real.log (1 + r) ≤ charRootPlus μ r - charRootMinus μ r := hbd.1.1
  have hlp_le : charRootPlus μ r ≤ -c * r := hbd.2.1.2
  have hlp_ge : -d * r ≤ charRootPlus μ r := hbd.2.1.1
  have hlm_le : charRootMinus μ r ≤ -c * Real.log (1 + r) := hbd.2.2.2
  have hlm_ge : -d * Real.log (1 + r) ≤ charRootMinus μ r := hbd.2.2.1
  have hlog_pos : 0 < Real.log (1 + r) := Real.log_pos (by linarith)
  have h1r_pos : 0 < 1 + r := by linarith
  have hdiff_pos : 0 < charRootPlus μ r - charRootMinus μ r :=
    lt_of_lt_of_le (mul_pos hc hlog_pos) hc_log
  have hD : 0 ≤ charDiscrim μ r := by
    have hdiff_eq : charRootPlus μ r - charRootMinus μ r = Real.sqrt (charDiscrim μ r) :=
      charRootPlus_sub_charRootMinus μ r
    by_contra hlt; push Not at hlt
    rw [Real.sqrt_eq_zero_of_nonpos hlt.le] at hdiff_eq
    linarith
  have ha_e_le_c : a_e ≤ c := min_le_left _ _
  have ha_e_le_mu : a_e ≤ 1 / μ := min_le_right _ _
  have hexp_lp : Real.exp (-t * (r ^ 2 + (charRootPlus μ r) ^ 2) / (μ * Real.log (1 + r))) ≤
      Real.exp (-a_e * t * r) := by
    rw [exp_chillHaraux_plus (by linarith) hr0 hD, Real.exp_le_exp]
    calc
      charRootPlus μ r * t ≤ (-c * r) * t := mul_le_mul_of_nonneg_right hlp_le ht
      _ = -(c * t * r) := by ring
      _ ≤ -(a_e * t * r) := neg_le_neg (by
        have := mul_le_mul_of_nonneg_right ha_e_le_c (mul_nonneg ht hr0.le)
        nlinarith)
      _ = -a_e * t * r := by ring
  have hexp_r2 : Real.exp (-t * r ^ 2 / (μ * Real.log (1 + r))) ≤ Real.exp (-a_e * t * r) := by
    rw [Real.exp_le_exp]
    have hrm := r_div_mu_le_sq_div (by linarith : 0 < μ) hr0
    calc
      -t * r ^ 2 / (μ * Real.log (1 + r)) = -(t * (r ^ 2 / (μ * Real.log (1 + r)))) := by ring
      _ ≤ -(t * (r / μ)) := neg_le_neg (mul_le_mul_of_nonneg_left hrm ht)
      _ = -(1 / μ * t * r) := by ring
      _ ≤ -(a_e * t * r) := neg_le_neg (by
        have := mul_le_mul_of_nonneg_right ha_e_le_mu (mul_nonneg ht hr0.le)
        nlinarith)
      _ = -a_e * t * r := by ring
  have hexp_lm : Real.exp (-t * (r ^ 2 + (charRootMinus μ r) ^ 2) / (μ * Real.log (1 + r))) ≤
      (1 + r) ^ (-c * t) := by
    rw [exp_chillHaraux_minus (by linarith) hr0 hD, Real.rpow_def_of_pos h1r_pos, Real.exp_le_exp]
    calc
      charRootMinus μ r * t ≤ (-c * Real.log (1 + r)) * t :=
        mul_le_mul_of_nonneg_right hlm_le ht
      _ = Real.log (1 + r) * (-c * t) := by ring
  have hrat_r : r / (charRootPlus μ r - charRootMinus μ r) ≤ (1 + δ₁) / c := by
    have h1 : r / (charRootPlus μ r - charRootMinus μ r) ≤ r / (c * Real.log (1 + r)) :=
      div_le_div_of_nonneg_left hr0.le (mul_pos hc hlog_pos) hc_log
    have h2 : r / (c * Real.log (1 + r)) = (r / Real.log (1 + r)) / c := by ring
    exact h1.trans (h2 ▸ div_le_div_of_nonneg_right (div_log_one_add_le_one_add hr0 hrδ) hc.le)
  have hlp_abs_div : |charRootPlus μ r / (charRootPlus μ r - charRootMinus μ r)| ≤
      d * (1 + δ₁) / c := by
    rw [abs_div, abs_of_pos hdiff_pos]
    have hlp_abs : |charRootPlus μ r| ≤ d * r := abs_le.mpr ⟨by linarith, by nlinarith⟩
    calc
      |charRootPlus μ r| / (charRootPlus μ r - charRootMinus μ r) ≤
          (d * r) / (charRootPlus μ r - charRootMinus μ r) :=
        div_le_div_of_nonneg_right hlp_abs hdiff_pos.le
      _ = d * (r / (charRootPlus μ r - charRootMinus μ r)) := by ring
      _ ≤ d * ((1 + δ₁) / c) := mul_le_mul_of_nonneg_left hrat_r hd.le
      _ = d * (1 + δ₁) / c := by ring
  have hlm_abs_div : |charRootMinus μ r / (charRootPlus μ r - charRootMinus μ r)| ≤ d / c := by
    rw [abs_div, abs_of_pos hdiff_pos]
    have hlm_abs : |charRootMinus μ r| ≤ d * Real.log (1 + r) :=
      abs_le.mpr ⟨by linarith, by nlinarith⟩
    calc
      |charRootMinus μ r| / (charRootPlus μ r - charRootMinus μ r) ≤
          (d * Real.log (1 + r)) / (c * Real.log (1 + r)) :=
        div_le_div₀ (by positivity) hlm_abs (mul_pos hc hlog_pos) hc_log
      _ = d / c := by field_simp
  have hE1 : ‖chillHarauxE1 μ r t (rem ξ)‖ ≤ ((1 + δ₁) / c) * D₁ * Real.exp (-a_e * t * r) := by
    rw [chillHarauxE1, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (Real.exp_pos _).le hdiff_pos.le)]
    calc
      Real.exp (-t * (r ^ 2 + (charRootPlus μ r) ^ 2) / (μ * Real.log (1 + r))) /
            (charRootPlus μ r - charRootMinus μ r) * ‖rem ξ‖ ≤
          (Real.exp (-a_e * t * r) / (charRootPlus μ r - charRootMinus μ r)) * (D₁ * r) :=
        mul_le_mul (div_le_div_of_nonneg_right hexp_lp hdiff_pos.le) (hrem ξ) (norm_nonneg _)
          (by positivity)
      _ = D₁ * (r / (charRootPlus μ r - charRootMinus μ r)) * Real.exp (-a_e * t * r) := by ring
      _ ≤ D₁ * ((1 + δ₁) / c) * Real.exp (-a_e * t * r) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat_r hD₁) (Real.exp_pos _).le
      _ = ((1 + δ₁) / c) * D₁ * Real.exp (-a_e * t * r) := by ring
  have hE2 : ‖chillHarauxE2 μ r t (w₀ ξ)‖ ≤ D₀ * Real.exp (-a_e * t * r) := by
    rw [chillHarauxE2, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul hexp_r2 (hw₀ ξ) (norm_nonneg _) (Real.exp_pos _).le).trans_eq (mul_comm _ _)
  have hE3 : ‖chillHarauxE3 μ r t (w₀ ξ)‖ ≤
      (d * (1 + δ₁) / c) * D₀ * Real.exp (-a_e * t * r) := by
    rw [chillHarauxE3, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.exp_pos _).le]
    have hdiv_eq : charRootPlus μ r / (charRootMinus μ r - charRootPlus μ r) =
        -(charRootPlus μ r / (charRootPlus μ r - charRootMinus μ r)) := by
      have : charRootMinus μ r - charRootPlus μ r = -(charRootPlus μ r - charRootMinus μ r) := by
        ring
      rw [this, div_neg]
    rw [hdiv_eq, abs_neg]
    exact (mul_le_mul (mul_le_mul hexp_r2 hlp_abs_div (abs_nonneg _) (Real.exp_pos _).le)
      (hw₀ ξ) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hE4 : ‖chillHarauxE4 μ r t (w₀ ξ)‖ ≤ (d / c) * D₀ * Real.exp (-a_e * t * r) := by
    rw [chillHarauxE4, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.exp_pos _).le]
    have h1exp : |1 - Real.exp (-t * (charRootPlus μ r) ^ 2 / (μ * Real.log (1 + r)))| ≤ 1 := by
      have harg : -t * (charRootPlus μ r) ^ 2 / (μ * Real.log (1 + r)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
          (by positivity)
      have hle1 := Real.exp_le_one_iff.mpr harg
      have hpos := Real.exp_pos (-t * (charRootPlus μ r) ^ 2 / (μ * Real.log (1 + r)))
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hfrac : |charRootMinus μ r *
        (1 - Real.exp (-t * (charRootPlus μ r) ^ 2 / (μ * Real.log (1 + r)))) /
        (charRootPlus μ r - charRootMinus μ r)| ≤ d / c := by
      have hrew : charRootMinus μ r *
          (1 - Real.exp (-t * (charRootPlus μ r) ^ 2 / (μ * Real.log (1 + r)))) /
          (charRootPlus μ r - charRootMinus μ r) =
          (charRootMinus μ r / (charRootPlus μ r - charRootMinus μ r)) *
            (1 - Real.exp (-t * (charRootPlus μ r) ^ 2 / (μ * Real.log (1 + r)))) := by ring
      rw [hrew, abs_mul]
      exact (mul_le_mul hlm_abs_div h1exp (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    exact (mul_le_mul (mul_le_mul hexp_r2 hfrac (abs_nonneg _) (Real.exp_pos _).le)
      (hw₀ ξ) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hE5 : ‖chillHarauxE5 μ r t (w₀ ξ)‖ ≤ (d * (1 + δ₁) / c) * D₀ * (1 + r) ^ (-c * t) := by
    rw [chillHarauxE5, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul (mul_le_mul hexp_lm hlp_abs_div (abs_nonneg _)
      (Real.rpow_nonneg h1r_pos.le _)) (hw₀ ξ) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hE6 : ‖chillHarauxE6 μ r t (rem ξ)‖ ≤ ((1 + δ₁) / c) * D₁ * (1 + r) ^ (-c * t) := by
    rw [chillHarauxE6, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (Real.exp_pos _).le hdiff_pos.le)]
    calc
      Real.exp (-t * (r ^ 2 + (charRootMinus μ r) ^ 2) / (μ * Real.log (1 + r))) /
            (charRootPlus μ r - charRootMinus μ r) * ‖rem ξ‖ ≤
          ((1 + r) ^ (-c * t) / (charRootPlus μ r - charRootMinus μ r)) * (D₁ * r) :=
        mul_le_mul (div_le_div_of_nonneg_right hexp_lm hdiff_pos.le) (hrem ξ) (norm_nonneg _)
          (by positivity)
      _ = D₁ * (r / (charRootPlus μ r - charRootMinus μ r)) * (1 + r) ^ (-c * t) := by ring
      _ ≤ D₁ * ((1 + δ₁) / c) * (1 + r) ^ (-c * t) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat_r hD₁)
          (Real.rpow_nonneg h1r_pos.le _)
      _ = ((1 + δ₁) / c) * D₁ * (1 + r) ^ (-c * t) := by ring
  have htri : ‖chillHarauxE1 μ r t (rem ξ) + chillHarauxE2 μ r t (w₀ ξ) +
      chillHarauxE3 μ r t (w₀ ξ) + chillHarauxE4 μ r t (w₀ ξ) +
      chillHarauxE5 μ r t (w₀ ξ) + chillHarauxE6 μ r t (rem ξ)‖ ≤
      ‖chillHarauxE1 μ r t (rem ξ)‖ + ‖chillHarauxE2 μ r t (w₀ ξ)‖ +
        ‖chillHarauxE3 μ r t (w₀ ξ)‖ + ‖chillHarauxE4 μ r t (w₀ ξ)‖ +
        ‖chillHarauxE5 μ r t (w₀ ξ)‖ + ‖chillHarauxE6 μ r t (rem ξ)‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    exact norm_add_le _ _
  have hK1 : (1 + δ₁) / c ≤ K := by
    have hnn : 0 ≤ (1 + δ₁) / c := by positivity
    have h2 : (1 + δ₁) / c ≤ 2 * (1 + δ₁) / c := by
      have : 2 * ((1 + δ₁) / c) = 2 * (1 + δ₁) / c := by ring
      linarith
    exact h2.trans (le_max_left _ _)
  have hK0 : 1 + d * (1 + δ₁) / c + d / c ≤ K := by
    have hnn : 0 ≤ d / c := by positivity
    have hrew : 1 + d * (2 + δ₁) / c + d / c - (1 + d * (1 + δ₁) / c + d / c) = d / c := by ring
    exact (by linarith :
      1 + d * (1 + δ₁) / c + d / c ≤ 1 + d * (2 + δ₁) / c + d / c).trans (le_max_right _ _)
  have hK0_5 : d * (1 + δ₁) / c ≤ K := by
    have hnn : 0 ≤ 1 + d / c + d / c := by positivity
    have hrew : 1 + d * (2 + δ₁) / c + d / c - d * (1 + δ₁) / c = 1 + d / c + d / c := by ring
    exact (by linarith :
      d * (1 + δ₁) / c ≤ 1 + d * (2 + δ₁) / c + d / c).trans (le_max_right _ _)
  have hK1_6 : (1 + δ₁) / c ≤ K := hK1
  have hsum_exp : ((1 + δ₁) / c) * D₁ + (1 + d * (1 + δ₁) / c + d / c) * D₀ ≤ K * (D₁ + D₀) := by
    have h1 := mul_le_mul_of_nonneg_right hK1 hD₁
    have h2 := mul_le_mul_of_nonneg_right hK0 hD₀
    linarith
  have hsum_log : ((1 + δ₁) / c) * D₁ + (d * (1 + δ₁) / c) * D₀ ≤ K * (D₁ + D₀) := by
    have h1 := mul_le_mul_of_nonneg_right hK1_6 hD₁
    have h2 := mul_le_mul_of_nonneg_right hK0_5 hD₀
    linarith
  calc
    ‖chillHarauxE1 μ r t (rem ξ) + chillHarauxE2 μ r t (w₀ ξ) + chillHarauxE3 μ r t (w₀ ξ) +
        chillHarauxE4 μ r t (w₀ ξ) + chillHarauxE5 μ r t (w₀ ξ) +
        chillHarauxE6 μ r t (rem ξ)‖ ≤
        (((1 + δ₁) / c) * D₁ + (1 + d * (1 + δ₁) / c + d / c) * D₀) * Real.exp (-a_e * t * r) +
          (((1 + δ₁) / c) * D₁ + (d * (1 + δ₁) / c) * D₀) * (1 + r) ^ (-c * t) := by
      have := htri.trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hE1 hE2) hE3)
        hE4) hE5) hE6)
      linarith
    _ ≤ K * (D₁ + D₀) * Real.exp (-a_e * t * r) + K * (D₁ + D₀) * (1 + r) ^ (-c * t) :=
      add_le_add (mul_le_mul_of_nonneg_right hsum_exp (Real.exp_pos _).le)
        (mul_le_mul_of_nonneg_right hsum_log (Real.rpow_nonneg h1r_pos.le _))
    _ = K * (D₁ + D₀) * (Real.exp (-a_e * t * r) + (1 + r) ^ (-c * t)) := by ring

private lemma radial_exp_and_lowFreq_ball {n : ℕ} (hn : 1 ≤ n) {a_e a_l δ₁ : ℝ}
    (hae : 0 < a_e) (hal : 0 < a_l) (hδ₁ : 0 < δ₁) :
    ∃ C > 0, ∀ t > 0,
      IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-a_e * t * ‖ξ‖))
        (Metric.closedBall 0 δ₁) ∧
      IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖ξ‖) ^ (-a_l * t))
        (Metric.closedBall 0 δ₁) ∧
      ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ₁,
        Real.exp (-a_e * t * ‖ξ‖) ≤ C * t ^ (-(n : ℝ)) ∧
      ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ₁,
        (1 + ‖ξ‖) ^ (-a_l * t) ≤ C * t ^ (-(n : ℝ)) := by
  have hp : (-1 : ℝ) < (n - 1 : ℕ) := by
    have : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  obtain ⟨Ce, hCe, he_bd⟩ := integral_Ioc_exp_neg_mul_rpow_le hp hae hδ₁
  obtain ⟨Cl, hCl, hl_bd⟩ := lemma1_lowFreq_integral_upper hp hδ₁ hal
  have hS : 0 < surfaceArea n := surfaceArea_pos hn
  have hn1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by rw [Nat.cast_sub hn, Nat.cast_one]; ring
  refine ⟨surfaceArea n * max Ce Cl, mul_pos hS (lt_max_of_lt_left hCe), fun t ht ↦ ?_⟩
  obtain ⟨hie, hle⟩ := he_bd t ht
  obtain ⟨hil, hll⟩ := hl_bd t ht
  have hint_e_rad : IntegrableOn (fun r ↦ r ^ (n - 1) * Real.exp (-a_e * t * r)) (Set.Ioc 0 δ₁) :=
    hie.congr_fun (fun r hr ↦ by rw [← Real.rpow_natCast r (n - 1)]; ring) measurableSet_Ioc
  have hint_l_rad : IntegrableOn (fun r ↦ r ^ (n - 1) * (1 + r) ^ (-a_l * t)) (Set.Ioc 0 δ₁) :=
    hil.congr_fun (fun r hr ↦ by rw [← Real.rpow_natCast r (n - 1)]; ring) measurableSet_Ioc
  refine ⟨(integrableOn_radial_closedBall_iff hn _ δ₁).mpr hint_e_rad,
    (integrableOn_radial_closedBall_iff hn _ δ₁).mpr hint_l_rad, ?_, ?_⟩
  · rw [integral_radial_closedBall_eq hn (fun r ↦ Real.exp (-a_e * t * r)) hδ₁.le]
    have heq : ∫ r in Set.Ioc 0 δ₁, r ^ (n - 1) * Real.exp (-a_e * t * r) =
        ∫ r in Set.Ioc 0 δ₁, Real.exp (-a_e * t * r) * r ^ ((n - 1 : ℕ) : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by
        rw [← Real.rpow_natCast r (n - 1)]; ring
    rw [heq]
    calc
      surfaceArea n * ∫ r in Set.Ioc 0 δ₁, Real.exp (-a_e * t * r) * r ^ ((n - 1 : ℕ) : ℝ) ≤
          surfaceArea n * (Ce * t ^ (-(((n - 1 : ℕ) : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hle hS.le
      _ ≤ surfaceArea n * (max Ce Cl * t ^ (-(n : ℝ))) := by
        rw [hn1]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_max_left Ce Cl) (Real.rpow_nonneg ht.le _)) hS.le
      _ = surfaceArea n * max Ce Cl * t ^ (-(n : ℝ)) := by ring
  · rw [integral_radial_closedBall_eq hn (fun r ↦ (1 + r) ^ (-a_l * t)) hδ₁.le]
    have heq : ∫ r in Set.Ioc 0 δ₁, r ^ (n - 1) * (1 + r) ^ (-a_l * t) =
        ∫ r in Set.Ioc 0 δ₁, (1 + r) ^ (-a_l * t) * r ^ ((n - 1 : ℕ) : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by
        rw [← Real.rpow_natCast r (n - 1)]; ring
    rw [heq]
    calc
      surfaceArea n * ∫ r in Set.Ioc 0 δ₁, (1 + r) ^ (-a_l * t) * r ^ ((n - 1 : ℕ) : ℝ) ≤
          surfaceArea n * (Cl * t ^ (-(((n - 1 : ℕ) : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hll hS.le
      _ ≤ surfaceArea n * (max Ce Cl * t ^ (-(n : ℝ))) := by
        rw [hn1]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_max_right Ce Cl) (Real.rpow_nonneg ht.le _)) hS.le
      _ = surfaceArea n * max Ce Cl * t ^ (-(n : ℝ)) := by ring

/-- Combined supercritical (`μ > 2`, `n ≥ 1`) low-frequency package on `closedBall 0 δ₁`: returns
`δ₁ ∈ (0, δ]` satisfying both the sharp two-sided root bounds of `lemma31_root_bounds` and the
low-frequency `L²` profile error estimate against `nuDiffProfile` for all `t > 0`. -/
theorem supercritical_lowFreq_package {n : ℕ} (hn : 1 ≤ n) {μ : ℝ} (hμ : 2 < μ) :
    ∃ δ₁ ∈ Set.Ioc 0 (dampingThreshold μ), ∃ c > 0, ∃ d > 0, ∃ C > 0,
      (∀ r ∈ Set.Icc 0 δ₁,
        (c * Real.log (1 + r) ≤ charRootPlus μ r - charRootMinus μ r ∧
          charRootPlus μ r - charRootMinus μ r ≤ d * Real.log (1 + r)) ∧
        (-d * r ≤ charRootPlus μ r ∧ charRootPlus μ r ≤ -c * r) ∧
        (-d * Real.log (1 + r) ≤ charRootMinus μ r ∧
          charRootMinus μ r ≤ -c * Real.log (1 + r))) ∧
      (∀ t > 0, ∀ (u₀ : H^{1}(EuclideanSpace ℝ (Fin n)))
          (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        Integrable (h1ToLp n u₀ : EuclideanSpace ℝ (Fin n) → ℂ) volume →
        Integrable (fun x ↦ (1 + ‖x‖) * ‖(u₁ : EuclideanSpace ℝ (Fin n) → ℂ) x‖) volume →
        (let P₁ := dataMass (u₁ : EuclideanSpace ℝ (Fin n) → ℂ)
        let D₀ := ∫ x, ‖(h1ToLp n u₀ : EuclideanSpace ℝ (Fin n) → ℂ) x‖
        let D₁ := weightedL1Norm (u₁ : EuclideanSpace ℝ (Fin n) → ℂ)
        IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          ‖(angularFourier n (h1ToLp n (waveSol n μ u₀ u₁ t)) : EuclideanSpace ℝ (Fin n) → ℂ) ξ -
            nuDiffProfile μ t P₁ ξ‖ ^ 2) (Metric.closedBall 0 δ₁) ∧
        ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ₁,
          ‖(angularFourier n (h1ToLp n (waveSol n μ u₀ u₁ t)) : EuclideanSpace ℝ (Fin n) → ℂ) ξ -
            nuDiffProfile μ t P₁ ξ‖ ^ 2 ≤ C * (D₀ ^ 2 + D₁ ^ 2) * t ^ (-(n : ℝ)))) := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨δ₁, hδ₁, c, hc, d, hd, hbounds⟩ := lemma31_root_bounds hμ
  have hδ₁_pos : 0 < δ₁ := hδ₁.1
  have hδ₁_lt : δ₁ < dampingThreshold μ := by
    have hc_log : c * Real.log (1 + δ₁) ≤ Real.sqrt (charDiscrim μ δ₁) := by
      simpa [charRootPlus_sub_charRootMinus] using (hbounds δ₁ ⟨hδ₁_pos.le, le_rfl⟩).1.1
    have hD_pos : 0 < charDiscrim μ δ₁ :=
      Real.sqrt_pos.mp (lt_of_lt_of_le (mul_pos hc (Real.log_pos (by linarith))) hc_log)
    by_contra hle; push Not at hle
    rcases hle.eq_or_lt with rfl | hgt
    · have hz : charDiscrim μ (dampingThreshold μ) = 0 := by
        rw [charDiscrim_eq_mul, dampingThreshold_spec hμ, zero_mul]
      linarith
    · exact absurd hD_pos (not_lt_of_gt (charDiscrim_neg_of_threshold_lt hμ hgt))
  let a_e := min c (1 / μ)
  have hae : 0 < a_e := lt_min hc (by positivity)
  obtain ⟨Cr, hCr, hrad⟩ :=
    radial_exp_and_lowFreq_ball hn (by positivity : 0 < 2 * a_e) (by positivity : 0 < 2 * c)
      hδ₁_pos
  let K := max (2 * (1 + δ₁) / c) (1 + d * (2 + δ₁) / c + d / c)
  have hK : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let C := 8 * K ^ 2 * Cr
  refine ⟨δ₁, hδ₁, c, hc, d, hd, C, by positivity, hbounds, fun t ht u₀ u₁ hu₀ hu₁ ↦ ?_⟩
  set P₁ := dataMass (u₁ : E → ℂ)
  set D₀ := ∫ x, ‖(h1ToLp n u₀ : E → ℂ) x‖
  set D₁ := weightedL1Norm (u₁ : E → ℂ)
  let wF := (angularFourier n (h1ToLp n (waveSol n μ u₀ u₁ t)) : E → ℂ)
  have hu₁_L1 : Integrable (u₁ : E → ℂ) volume :=
    integrable_of_integrable_weightedL1 (Lp.aestronglyMeasurable u₁) hu₁
  have hne0_ae : ∀ᵐ ξ ∂(volume : Measure E), ξ ≠ 0 := by
    rw [ae_iff]
    have hsub : {ξ : E | ¬ ξ ≠ 0} ⊆ Metric.sphere (0 : E) 0 := by
      intro ξ hξ
      simp only [Set.mem_ofPred_eq, not_not] at hξ
      simp [hξ]
    exact measure_mono_null hsub (sphere_volume_zero hn 0)
  have hmeas : AEStronglyMeasurable (fun ξ : E ↦ ‖wF ξ - nuDiffProfile μ t P₁ ξ‖ ^ 2) volume :=
    ((Lp.aestronglyMeasurable _).sub
      (measurable_nuDiffProfile μ t P₁).aestronglyMeasurable).norm.pow 2
  let w₀ := angularFourierIntegral (h1ToLp n u₀ : E → ℂ)
  let rem : E → ℂ := fun ξ ↦ cosRemainder (u₁ : E → ℂ) ξ - Complex.I * sinRemainder (u₁ : E → ℂ) ξ
  have hw₀ : ∀ ξ, ‖w₀ ξ‖ ≤ D₀ := fun ξ ↦ norm_angularFourierIntegral_le hu₀ ξ
  have hrem : ∀ ξ, ‖rem ξ‖ ≤ D₁ * ‖ξ‖ :=
    fun ξ ↦ norm_cosRemainder_sub_I_mul_sinRemainder_le (Lp.aestronglyMeasurable u₁) hu₁ ξ
  have hD₀ : 0 ≤ D₀ := integral_nonneg fun _ ↦ norm_nonneg _
  have hD₁ : 0 ≤ D₁ := weightedL1Norm_nonneg _
  have hch_bd := chillHaraux_ae_bound hμ hδ₁_pos hc hd hbounds ht.le hD₀ hD₁ hw₀ hrem
  have hpt : ∀ᵐ ξ ∂(volume.restrict (Metric.closedBall (0 : E) δ₁) : Measure E),
      ‖wF ξ - nuDiffProfile μ t P₁ ξ‖ ^ 2 ≤
        4 * K ^ 2 * (D₀ ^ 2 + D₁ ^ 2) * Real.exp (-2 * a_e * t * ‖ξ‖) +
          4 * K ^ 2 * (D₀ ^ 2 + D₁ ^ 2) * (1 + ‖ξ‖) ^ (-2 * c * t) := by
    have hball_ae := ae_restrict_mem (μ := (volume : Measure E))
      (measurableSet_closedBall (x := (0 : E)) (ε := δ₁))
    have h_ae : ∀ᵐ ξ ∂(volume : Measure E),
        wF ξ = (odeSol0 μ ‖ξ‖ t : ℂ) * w₀ ξ +
            (odeSol1 μ ‖ξ‖ t : ℂ) * (P₁ + rem ξ) ∧ ξ ≠ 0 := by
      filter_upwards [angularFourier_h1ToLp_waveSol (μ := μ) (by linarith : 0 ≤ μ) ht.le u₀ u₁,
        coeFn_angularFourier_of_integrable hu₀, coeFn_angularFourier_of_integrable hu₁_L1,
        hne0_ae] with ξ hw hw0 hw1 hne0
      refine ⟨?_, hne0⟩
      dsimp only [wF]
      rw [hw, hw0, hw1, angularFourierIntegral_eq_dataMass_add hu₁_L1 ξ]
    filter_upwards [ae_restrict_of_ae h_ae, hball_ae] with ξ ⟨hw_eq, hne0⟩ hξ_ball
    rw [Set.mem_ofPred_eq, mem_closedBall_zero_iff] at hξ_ball
    have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hne0
    have hξ_lt : ‖ξ‖ < dampingThreshold μ := hξ_ball.trans_lt hδ₁_lt
    rw [hw_eq, nuDiffProfile_eq_odeSol1_of_lt hμ t P₁ hξ_lt,
      ode_diffusive_sub_eq_chillHaraux hμ hξ_pos hξ_lt]
    have h1 := hch_bd ξ hξ_pos hξ_ball
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hsq_exp : Real.exp (-a_e * t * ‖ξ‖) ^ 2 = Real.exp (-2 * a_e * t * ‖ξ‖) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hsq_log : ((1 + ‖ξ‖) ^ (-c * t)) ^ 2 = (1 + ‖ξ‖) ^ (-2 * c * t) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    have hxy : ∀ x y : ℝ, (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := fun x y ↦ by
      nlinarith [sq_nonneg (x - y)]
    have hsum_d : (D₁ + D₀) ^ 2 ≤ 2 * (D₀ ^ 2 + D₁ ^ 2) := by nlinarith [sq_nonneg (D₁ - D₀)]
    calc
      ‖chillHarauxE1 μ ‖ξ‖ t (rem ξ) + chillHarauxE2 μ ‖ξ‖ t (w₀ ξ) +
          chillHarauxE3 μ ‖ξ‖ t (w₀ ξ) + chillHarauxE4 μ ‖ξ‖ t (w₀ ξ) +
          chillHarauxE5 μ ‖ξ‖ t (w₀ ξ) + chillHarauxE6 μ ‖ξ‖ t (rem ξ)‖ ^ 2 ≤
          (K * (D₁ + D₀) * (Real.exp (-a_e * t * ‖ξ‖) + (1 + ‖ξ‖) ^ (-c * t))) ^ 2 := h2
      _ = K ^ 2 * (D₁ + D₀) ^ 2 * (Real.exp (-a_e * t * ‖ξ‖) + (1 + ‖ξ‖) ^ (-c * t)) ^ 2 := by
        ring
      _ ≤ K ^ 2 * (2 * (D₀ ^ 2 + D₁ ^ 2)) *
          (2 * (Real.exp (-a_e * t * ‖ξ‖) ^ 2 + ((1 + ‖ξ‖) ^ (-c * t)) ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsum_d (sq_nonneg _)) (hxy _ _) (sq_nonneg _)
          (by positivity)
      _ = 4 * K ^ 2 * (D₀ ^ 2 + D₁ ^ 2) * Real.exp (-2 * a_e * t * ‖ξ‖) +
          4 * K ^ 2 * (D₀ ^ 2 + D₁ ^ 2) * (1 + ‖ξ‖) ^ (-2 * c * t) := by
        rw [hsq_exp, hsq_log]; ring
  obtain ⟨hie, hil, hle, hll⟩ := hrad t ht
  have heq_e : (fun ξ : E ↦ Real.exp (-2 * a_e * t * ‖ξ‖)) =
      fun ξ : E ↦ Real.exp (-(2 * a_e) * t * ‖ξ‖) := funext fun ξ ↦ by ring_nf
  have heq_l : (fun ξ : E ↦ (1 + ‖ξ‖) ^ (-2 * c * t)) =
      fun ξ : E ↦ (1 + ‖ξ‖) ^ (-(2 * c) * t) := funext fun ξ ↦ by ring_nf
  rw [← heq_e] at hie hle
  rw [← heq_l] at hil hll
  let M : ℝ := 4 * K ^ 2 * (D₀ ^ 2 + D₁ ^ 2)
  obtain ⟨hint, hbd⟩ := integrableOn_and_setIntegral_le_combo hmeas (fun _ ↦ sq_nonneg _)
    (by positivity : 0 ≤ M) (by positivity : 0 ≤ M) hpt hie hle hil hll
  refine ⟨hint, hbd.trans_eq (by dsimp only [M, C]; ring)⟩

/-- Supercritical (`μ > 2`, `n ≥ 1`) low-frequency `L²` profile error estimate: there exists
`δ₁ ∈ (0, δ]` such that `∫_{|ξ| ≤ δ₁} ‖ŵ(t, ξ) - ν(t, ξ)‖² dξ ≤ C (‖u₀‖₁² + ‖u₁‖_{1,1}²) t^{-n}`
for all `t > 0`. -/
theorem lemma32_lowFreq_error {n : ℕ} (hn : 1 ≤ n) {μ : ℝ} (hμ : 2 < μ) :
    ∃ δ₁ ∈ Set.Ioc 0 (dampingThreshold μ), ∃ C > 0, ∀ t > 0,
      ∀ (u₀ : H^{1}(EuclideanSpace ℝ (Fin n)))
        (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        Integrable (h1ToLp n u₀ : EuclideanSpace ℝ (Fin n) → ℂ) volume →
        Integrable (fun x ↦ (1 + ‖x‖) * ‖(u₁ : EuclideanSpace ℝ (Fin n) → ℂ) x‖) volume →
        (let P₁ := dataMass (u₁ : EuclideanSpace ℝ (Fin n) → ℂ)
        let D₀ := ∫ x, ‖(h1ToLp n u₀ : EuclideanSpace ℝ (Fin n) → ℂ) x‖
        let D₁ := weightedL1Norm (u₁ : EuclideanSpace ℝ (Fin n) → ℂ)
        IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          ‖(angularFourier n (h1ToLp n (waveSol n μ u₀ u₁ t)) : EuclideanSpace ℝ (Fin n) → ℂ) ξ -
            nuDiffProfile μ t P₁ ξ‖ ^ 2) (Metric.closedBall 0 δ₁) ∧
        ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ₁,
          ‖(angularFourier n (h1ToLp n (waveSol n μ u₀ u₁ t)) : EuclideanSpace ℝ (Fin n) → ℂ) ξ -
            nuDiffProfile μ t P₁ ξ‖ ^ 2 ≤ C * (D₀ ^ 2 + D₁ ^ 2) * t ^ (-(n : ℝ))) := by
  obtain ⟨δ₁, hδ₁, _, _, _, _, C, hC, _, hbd⟩ := supercritical_lowFreq_package hn hμ
  exact ⟨δ₁, hδ₁, C, hC, hbd⟩

/-! ### Middle-Frequency Decay -/

private lemma dampingRate_ge_on_annulus {μ δ₁ r : ℝ} (hμ : 2 < μ) (hδ₁ : 0 < δ₁)
    (hr₁ : δ₁ ≤ r) (hrδ : r ≤ dampingThreshold μ) :
    μ * δ₁ ^ 2 * Real.log (1 + δ₁) /
        ((dampingThreshold μ) ^ 2 + (μ * Real.log (1 + dampingThreshold μ)) ^ 2) ≤
      dampingRate μ r := by
  let δ := dampingThreshold μ
  change μ * δ₁ ^ 2 * Real.log (1 + δ₁) / (δ ^ 2 + (μ * Real.log (1 + δ)) ^ 2) ≤
    dampingRate μ r
  have hr0 : 0 < r := hδ₁.trans_le hr₁
  have hlog₁ : 0 < Real.log (1 + δ₁) := Real.log_pos (by linarith)
  have hlog_mono₁ : Real.log (1 + δ₁) ≤ Real.log (1 + r) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog_mono₂ : Real.log (1 + r) ≤ Real.log (1 + δ) :=
    Real.log_le_log (by linarith) (by linarith)
  have hnum : μ * δ₁ ^ 2 * Real.log (1 + δ₁) ≤ μ * r ^ 2 * Real.log (1 + r) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ₁.le hr₁ 2) (by linarith))
      hlog_mono₁ hlog₁.le (by positivity)
  have hden : r ^ 2 + (μ * Real.log (1 + r)) ^ 2 ≤ δ ^ 2 + (μ * Real.log (1 + δ)) ^ 2 := by
    have h1 : r ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hr0.le hrδ 2
    have h2 : (μ * Real.log (1 + r)) ^ 2 ≤ (μ * Real.log (1 + δ)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) (hlog₁.le.trans hlog_mono₁))
        (mul_le_mul_of_nonneg_left hlog_mono₂ (by linarith)) 2
    linarith
  have hden_pos : 0 < r ^ 2 + (μ * Real.log (1 + r)) ^ 2 :=
    add_pos (sq_pos_of_pos hr0) (sq_pos_of_pos (mul_pos (by linarith) (hlog₁.trans_le hlog_mono₁)))
  have hnum_r_nn : 0 ≤ μ * r ^ 2 * Real.log (1 + r) :=
    mul_nonneg (by positivity) (hlog₁.le.trans hlog_mono₁)
  rw [dampingRate_def]
  exact div_le_div₀ hnum_r_nn hnum hden_pos hden

/-- Middle-frequency exponential decay for the Fourier solution `ŵ(t, ξ)` on the annulus
`δ₁ ≤ ‖ξ‖ ≤ δ` (`μ > 2`, `0 < δ₁`, `δ = dampingThreshold μ`). -/
theorem middleFreq_wave_decay {n : ℕ} {μ δ₁ : ℝ} (hμ : 2 < μ) (hδ₁ : 0 < δ₁) :
    ∃ C > 0, ∃ α > 0, ∀ t ≥ (0 : ℝ),
      ∀ (u₀ : H^{1}(EuclideanSpace ℝ (Fin n)))
        (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          ‖(angularFourier n (h1ToLp n (waveSol n μ u₀ u₁ t)) :
            EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2)
          {ξ | δ₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ dampingThreshold μ} ∧
        ∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | δ₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ dampingThreshold μ},
          ‖(angularFourier n (h1ToLp n (waveSol n μ u₀ u₁ t)) :
            EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2 ≤
          C * (‖h1ToLp n u₀‖ ^ 2 + ‖u₁‖ ^ 2) * Real.exp (-α * t) := by
  let E := EuclideanSpace ℝ (Fin n)
  let δ := dampingThreshold μ
  let A := μ * δ₁ ^ 2 * Real.log (1 + δ₁) / (δ ^ 2 + (μ * Real.log (1 + δ)) ^ 2)
  have hlog₁ : 0 < Real.log (1 + δ₁) := Real.log_pos (by linarith)
  have hδ_pos : 0 < δ := dampingThreshold_pos hμ
  have hA_pos : 0 < A := by positivity
  let α := A / 2
  let M := 4 * max (1 : ℝ) (δ₁ ^ (-2 : ℝ))
  let C := M * (2 * π) ^ n
  refine ⟨C, by positivity, α, by positivity, fun t ht u₀ u₁ ↦ ?_⟩
  let S : Set E := {ξ | δ₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ δ}
  let wF := (angularFourier n (h1ToLp n (waveSol n μ u₀ u₁ t)) : E → ℂ)
  let u₀F := (angularFourier n (h1ToLp n u₀) : E → ℂ)
  let u₁F := (angularFourier n u₁ : E → ℂ)
  have hS_meas : MeasurableSet S :=
    (measurableSet_le measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hint_wF : Integrable (fun ξ : E ↦ ‖wF ξ‖ ^ 2) volume :=
    (Lp.memLp _).integrable_norm_pow two_ne_zero
  have hint_dom : Integrable (fun ξ : E ↦ ‖u₀F ξ‖ ^ 2 + ‖u₁F ξ‖ ^ 2) volume :=
    ((Lp.memLp _).integrable_norm_pow two_ne_zero).add
      ((Lp.memLp _).integrable_norm_pow two_ne_zero)
  refine ⟨hint_wF.integrableOn, ?_⟩
  have hpt : ∀ᵐ ξ ∂(volume.restrict S : Measure E),
      ‖wF ξ‖ ^ 2 ≤ M * Real.exp (-α * t) * (‖u₀F ξ‖ ^ 2 + ‖u₁F ξ‖ ^ 2) := by
    filter_upwards [ae_restrict_of_ae
        (angularFourier_h1ToLp_waveSol (μ := μ) (by linarith : 0 ≤ μ) ht u₀ u₁),
      ae_restrict_mem hS_meas] with ξ hξ_w (hξ_S : δ₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ δ)
    have hr0 : 0 < ‖ξ‖ := hδ₁.trans_le hξ_S.1
    have hlyap := fourier_energy_exp_decay (by linarith : 0 < μ) hr0 ht (u₀F ξ) (u₁F ξ)
    rw [← hξ_w] at hlyap
    have hrate : α ≤ dampingRate μ ‖ξ‖ / 2 :=
      div_le_div_of_nonneg_right
        (dampingRate_ge_on_annulus hμ hδ₁ hξ_S.1 hξ_S.2) zero_le_two
    have hexp : Real.exp (-(dampingRate μ ‖ξ‖ / 2) * t) ≤ Real.exp (-α * t) := by
      rw [Real.exp_le_exp]; nlinarith
    have hinv_r : ‖ξ‖ ^ (-2 : ℝ) ≤ δ₁ ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hδ₁ hξ_S.1 (by norm_num)
    have hdiv_norm : ‖wF ξ‖ ^ 2 ≤
        4 * Real.exp (-α * t) * (‖u₀F ξ‖ ^ 2 + δ₁ ^ (-2 : ℝ) * ‖u₁F ξ‖ ^ 2) := by
      have hr2_pos : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos hr0
      rw [← le_div_iff₀' hr2_pos] at hlyap
      have hr2_inv : (‖ξ‖ ^ 2)⁻¹ = ‖ξ‖ ^ (-2 : ℝ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_neg hr0.le]; norm_num
      have hrhs : (4 * Real.exp (-(dampingRate μ ‖ξ‖ / 2) * t) *
          (‖ξ‖ ^ 2 * ‖u₀F ξ‖ ^ 2 + ‖u₁F ξ‖ ^ 2)) / ‖ξ‖ ^ 2 =
          4 * Real.exp (-(dampingRate μ ‖ξ‖ / 2) * t) *
            (‖u₀F ξ‖ ^ 2 + ‖ξ‖ ^ (-2 : ℝ) * ‖u₁F ξ‖ ^ 2) := by
        rw [← hr2_inv]; field_simp
      rw [hrhs] at hlyap
      have hterm : ‖u₀F ξ‖ ^ 2 + ‖ξ‖ ^ (-2 : ℝ) * ‖u₁F ξ‖ ^ 2 ≤
          ‖u₀F ξ‖ ^ 2 + δ₁ ^ (-2 : ℝ) * ‖u₁F ξ‖ ^ 2 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hinv_r (sq_nonneg _))
      calc
        ‖wF ξ‖ ^ 2 ≤ 4 * Real.exp (-(dampingRate μ ‖ξ‖ / 2) * t) *
            (‖u₀F ξ‖ ^ 2 + ‖ξ‖ ^ (-2 : ℝ) * ‖u₁F ξ‖ ^ 2) := hlyap
        _ ≤ (4 * Real.exp (-α * t)) * (‖u₀F ξ‖ ^ 2 + δ₁ ^ (-2 : ℝ) * ‖u₁F ξ‖ ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp (by norm_num)) hterm (by positivity)
            (by positivity)
    have hmax : ‖u₀F ξ‖ ^ 2 + δ₁ ^ (-2 : ℝ) * ‖u₁F ξ‖ ^ 2 ≤
        max (1 : ℝ) (δ₁ ^ (-2 : ℝ)) * (‖u₀F ξ‖ ^ 2 + ‖u₁F ξ‖ ^ 2) := by
      have h1 : ‖u₀F ξ‖ ^ 2 ≤ max (1 : ℝ) (δ₁ ^ (-2 : ℝ)) * ‖u₀F ξ‖ ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) (le_max_left _ _)
      have h2 : δ₁ ^ (-2 : ℝ) * ‖u₁F ξ‖ ^ 2 ≤ max (1 : ℝ) (δ₁ ^ (-2 : ℝ)) * ‖u₁F ξ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
      linarith
    exact hdiv_norm.trans ((mul_le_mul_of_nonneg_left hmax (by positivity)).trans_eq (by
      dsimp only [M]; ring))
  have hmono : ∫ ξ in S, ‖wF ξ‖ ^ 2 ≤
      ∫ ξ in S, M * Real.exp (-α * t) * (‖u₀F ξ‖ ^ 2 + ‖u₁F ξ‖ ^ 2) := by
    simpa only [Pi.add_apply] using
      integral_mono_ae hint_wF.integrableOn (hint_dom.integrableOn.const_mul _) hpt
  have hset : ∫ ξ in S, M * Real.exp (-α * t) * (‖u₀F ξ‖ ^ 2 + ‖u₁F ξ‖ ^ 2) ≤
      M * Real.exp (-α * t) * ∫ ξ : E, ‖u₀F ξ‖ ^ 2 + ‖u₁F ξ‖ ^ 2 := by
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left (setIntegral_le_integral hint_dom (Filter.Eventually.of_forall
      fun ξ ↦ by positivity)) (by positivity)
  have hplanch : ∫ ξ : E, ‖u₀F ξ‖ ^ 2 + ‖u₁F ξ‖ ^ 2 =
      (2 * π) ^ n * (‖h1ToLp n u₀‖ ^ 2 + ‖u₁‖ ^ 2) := by
    rw [integral_add ((Lp.memLp _).integrable_norm_pow two_ne_zero)
        ((Lp.memLp _).integrable_norm_pow two_ne_zero),
      integral_norm_sq_angularFourier, integral_norm_sq_angularFourier,
      MeasureTheory.Lp.integral_norm_sq_eq_norm_sq, MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
    ring
  calc
    ∫ ξ in S, ‖wF ξ‖ ^ 2 ≤
        M * Real.exp (-α * t) * ∫ ξ : E, ‖u₀F ξ‖ ^ 2 + ‖u₁F ξ‖ ^ 2 := hmono.trans hset
    _ = C * (‖h1ToLp n u₀‖ ^ 2 + ‖u₁‖ ^ 2) * Real.exp (-α * t) := by
      rw [hplanch]; dsimp only [C]; ring

/-- Middle-frequency exponential decay for the diffusive profile `nuDiffProfile` on the annulus
`δ₁ ≤ ‖ξ‖ ≤ δ` (`μ > 2`, `0 < δ₁`, `δ = dampingThreshold μ`). -/
theorem middleFreq_nuDiff_decay {n : ℕ} {μ δ₁ : ℝ} (hμ : 2 < μ) (hδ₁ : 0 < δ₁) :
    ∃ C > 0, ∃ α > 0, ∀ t ≥ (1 : ℝ), ∀ P₁ : ℂ,
      IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖nuDiffProfile μ t P₁ ξ‖ ^ 2)
        {ξ | δ₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ dampingThreshold μ} ∧
      ∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | δ₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ dampingThreshold μ},
        ‖nuDiffProfile μ t P₁ ξ‖ ^ 2 ≤ C * ‖P₁‖ ^ 2 * Real.exp (-α * t) := by
  let E := EuclideanSpace ℝ (Fin n)
  let δ := dampingThreshold μ
  have hδ_pos : 0 < δ := dampingThreshold_pos hμ
  have hlog_δ : 0 < Real.log (1 + δ) := Real.log_pos (by linarith)
  let a := δ₁ ^ 2 / (μ * Real.log (1 + δ))
  have ha : 0 < a := by positivity
  obtain ⟨Cexp, hCexp, hexp⟩ := rpow_mul_exp_neg_le_rpow (k := 2) (p := 0) (α := a) ha
  let volS := (volume : Measure E).real (Metric.closedBall 0 δ)
  let S : Set E := {ξ | δ₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ δ}
  have hS_meas : MeasurableSet S :=
    (measurableSet_le measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hS_sub : S ⊆ Metric.closedBall 0 δ := fun ξ hξ ↦ mem_closedBall_zero_iff.mpr hξ.2
  have hS_fin : (volume : Measure E) S ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_closedBall (0 : E) δ).measure_lt_top.ne (measure_mono hS_sub)
  let C := (volS + 1) * Cexp
  refine ⟨C, by positivity, a, ha, fun t ht P₁ ↦ ?_⟩
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hmeas : AEStronglyMeasurable (fun ξ : E ↦ ‖nuDiffProfile μ t P₁ ξ‖ ^ 2) volume :=
    (measurable_nuDiffProfile μ t P₁).aestronglyMeasurable.norm.pow 2
  have hint_const : IntegrableOn (fun _ : E ↦ t ^ 2 * ‖P₁‖ ^ 2 * Real.exp (-2 * a * t)) S :=
    integrableOn_const (hs := hS_fin)
  have hpt : ∀ ξ ∈ S, ‖nuDiffProfile μ t P₁ ξ‖ ^ 2 ≤ t ^ 2 * ‖P₁‖ ^ 2 * Real.exp (-2 * a * t) := by
    intro ξ hξ
    by_cases hlt : ‖ξ‖ < δ
    · have hrpos : 0 < ‖ξ‖ := hδ₁.trans_le hξ.1
      have hD : 0 ≤ charDiscrim μ ‖ξ‖ := charDiscrim_nonneg_of_le_threshold hμ hrpos.le hξ.2
      have hrat := neg_two_mul_charRootPlus_eq (by linarith) hrpos hD
      have hlog_le : Real.log (1 + ‖ξ‖) ≤ Real.log (1 + δ) :=
        Real.log_le_log (by linarith) (by linarith [hξ.2])
      have hsq_D : Real.sqrt (charDiscrim μ ‖ξ‖) ≤ μ * Real.log (1 + δ) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [charDiscrim_def]
        have h1 : (Real.log (1 + ‖ξ‖)) ^ 2 ≤ (Real.log (1 + δ)) ^ 2 :=
          pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_le 2
        nlinarith [sq_nonneg ‖ξ‖]
      have hden_le : μ * Real.log (1 + ‖ξ‖) + Real.sqrt (charDiscrim μ ‖ξ‖) ≤
          2 * μ * Real.log (1 + δ) := by
        nlinarith [mul_le_mul_of_nonneg_left hlog_le (by linarith : 0 ≤ μ)]
      have hden_pos : 0 < μ * Real.log (1 + ‖ξ‖) + Real.sqrt (charDiscrim μ ‖ξ‖) :=
        add_pos_of_pos_of_nonneg (mul_pos (by linarith) (Real.log_pos (by linarith)))
          (Real.sqrt_nonneg _)
      have h2a_le : 2 * a ≤ -2 * charRootPlus μ ‖ξ‖ := by
        rw [hrat, le_div_iff₀ hden_pos]
        have h1 : 2 * a * (2 * μ * Real.log (1 + δ)) = 4 * δ₁ ^ 2 := by
          dsimp only [a]; field_simp; ring
        have h2 : 4 * δ₁ ^ 2 ≤ 4 * ‖ξ‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ₁.le hξ.1 2) zero_le_four
        calc
          2 * a * (μ * Real.log (1 + ‖ξ‖) + Real.sqrt (charDiscrim μ ‖ξ‖)) ≤
              2 * a * (2 * μ * Real.log (1 + δ)) :=
            mul_le_mul_of_nonneg_left hden_le (by positivity)
          _ = 4 * δ₁ ^ 2 := h1
          _ ≤ 4 * ‖ξ‖ ^ 2 := h2
      have hdiff_nn : 0 ≤ (charRootPlus μ ‖ξ‖ - charRootMinus μ ‖ξ‖) * t := by
        rw [charRootPlus_sub_charRootMinus]
        exact mul_nonneg (Real.sqrt_nonneg _) htpos.le
      have hquot_le : |1 - Real.exp (-((charRootPlus μ ‖ξ‖ - charRootMinus μ ‖ξ‖) * t))| ≤
          (charRootPlus μ ‖ξ‖ - charRootMinus μ ‖ξ‖) * t := by
        have h0 := one_sub_exp_neg_le_self ((charRootPlus μ ‖ξ‖ - charRootMinus μ ‖ξ‖) * t)
        have h1 : 0 ≤ 1 - Real.exp (-((charRootPlus μ ‖ξ‖ - charRootMinus μ ‖ξ‖) * t)) :=
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hdiff_nn))
        rwa [abs_of_nonneg h1]
      have hsol_abs : |Real.exp (charRootPlus μ ‖ξ‖ * t) - Real.exp (charRootMinus μ ‖ξ‖ * t)| /
            (charRootPlus μ ‖ξ‖ - charRootMinus μ ‖ξ‖) ≤ t * Real.exp (-a * t) := by
        have hD_pos : 0 < charDiscrim μ ‖ξ‖ := charDiscrim_pos_of_lt_threshold hμ hrpos hlt
        have hdiff_pos : 0 < charRootPlus μ ‖ξ‖ - charRootMinus μ ‖ξ‖ := by
          rw [charRootPlus_sub_charRootMinus]; exact Real.sqrt_pos.mpr hD_pos
        have hfac : Real.exp (charRootPlus μ ‖ξ‖ * t) - Real.exp (charRootMinus μ ‖ξ‖ * t) =
            Real.exp (charRootPlus μ ‖ξ‖ * t) *
              (1 - Real.exp (-((charRootPlus μ ‖ξ‖ - charRootMinus μ ‖ξ‖) * t))) := by
          rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
        have hexp_bd : Real.exp (charRootPlus μ ‖ξ‖ * t) ≤ Real.exp (-a * t) := by
          rw [Real.exp_le_exp]; linarith [mul_le_mul_of_nonneg_right h2a_le htpos.le]
        rw [hfac, abs_mul, abs_of_pos (Real.exp_pos _), div_le_iff₀ hdiff_pos]
        calc
          Real.exp (charRootPlus μ ‖ξ‖ * t) *
              |1 - Real.exp (-((charRootPlus μ ‖ξ‖ - charRootMinus μ ‖ξ‖) * t))| ≤
              Real.exp (-a * t) * ((charRootPlus μ ‖ξ‖ - charRootMinus μ ‖ξ‖) * t) :=
            mul_le_mul hexp_bd hquot_le (abs_nonneg _) (Real.exp_pos _).le
          _ = t * Real.exp (-a * t) * (charRootPlus μ ‖ξ‖ - charRootMinus μ ‖ξ‖) := by ring
      have hdiff_r_nn : 0 ≤ charRootPlus μ ‖ξ‖ - charRootMinus μ ‖ξ‖ := by
        rw [charRootPlus_sub_charRootMinus]; exact Real.sqrt_nonneg _
      rw [nuDiffProfile_eq_of_lt μ t P₁ hrpos hlt, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_div, abs_of_nonneg hdiff_r_nn]
      have h1 := mul_le_mul_of_nonneg_right hsol_abs (norm_nonneg P₁)
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      have hexp2 : Real.exp (-a * t) ^ 2 = Real.exp (-2 * a * t) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      exact h2.trans_eq (by rw [mul_pow, mul_pow, hexp2]; ring)
    · rw [nuDiffProfile_eq_zero_of_le hμ t P₁ (not_lt.mp hlt), norm_zero]
      simp only [zero_pow two_ne_zero]; positivity
  have hint_S : IntegrableOn (fun ξ : E ↦ ‖nuDiffProfile μ t P₁ ξ‖ ^ 2) S := by
    refine hint_const.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem hS_meas] with ξ hξ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt ξ hξ
  refine ⟨hint_S, ?_⟩
  have hmono := setIntegral_mono_on hint_S hint_const hS_meas hpt
  rw [setIntegral_const, smul_eq_mul] at hmono
  have ht2 : t ^ 2 * Real.exp (-a * t) ≤ Cexp := by simpa using hexp t ht
  have hexp_split : t ^ 2 * Real.exp (-2 * a * t) ≤ Cexp * Real.exp (-a * t) := by
    have he : Real.exp (-2 * a * t) = Real.exp (-a * t) * Real.exp (-a * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [he]
    calc
      t ^ 2 * (Real.exp (-a * t) * Real.exp (-a * t)) =
          (t ^ 2 * Real.exp (-a * t)) * Real.exp (-a * t) := by ring
      _ ≤ Cexp * Real.exp (-a * t) := mul_le_mul_of_nonneg_right ht2 (Real.exp_pos _).le
  have hvol : (volume : Measure E).real S ≤ volS + 1 :=
    (measureReal_mono hS_sub (isCompact_closedBall (0 : E) δ).measure_lt_top.ne).trans
      (le_add_of_nonneg_right zero_le_one)
  calc
    ∫ ξ in S, ‖nuDiffProfile μ t P₁ ξ‖ ^ 2 ≤
        (volume : Measure E).real S * (t ^ 2 * ‖P₁‖ ^ 2 * Real.exp (-2 * a * t)) := hmono
    _ ≤ (volS + 1) * (‖P₁‖ ^ 2 * (Cexp * Real.exp (-a * t))) :=
      mul_le_mul hvol ((mul_le_mul_of_nonneg_left hexp_split (sq_nonneg ‖P₁‖)).trans_eq' (by ring))
        (by positivity) (by positivity)
    _ = C * ‖P₁‖ ^ 2 * Real.exp (-a * t) := by dsimp only [C]; ring

/-! ### High-Frequency Exponential Decay on `{δ ≤ ‖ξ‖}` (`Lemma 3.3`) -/

private lemma norm_wave_highFreq_ae_le {n : ℕ} {μ t : ℝ} (hμ : 2 < μ) (ht : 0 ≤ t)
    (u₀ : H^{1}(EuclideanSpace ℝ (Fin n)))
    (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hu₀ : Integrable (h1ToLp n u₀ : EuclideanSpace ℝ (Fin n) → ℂ) volume)
    (hu₁ : Integrable (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) volume) :
    let N₀ := ∫ x, ‖(h1ToLp n u₀ : EuclideanSpace ℝ (Fin n) → ℂ) x‖
    let N₁ := ∫ x, ‖(u₁ : EuclideanSpace ℝ (Fin n) → ℂ) x‖
    ∀ᵐ ξ ∂(volume.restrict {ξ : EuclideanSpace ℝ (Fin n) | dampingThreshold μ < ‖ξ‖} :
        Measure (EuclideanSpace ℝ (Fin n))),
      ‖(angularFourier n (h1ToLp n (waveSol n μ u₀ u₁ t)) : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ≤
        (1 + ‖ξ‖) ^ (-(t * μ / 2)) * (N₀ + t * N₁ + μ / 2 * t * ‖ξ‖ * N₀) := by
  intro N₀ N₁
  let E := EuclideanSpace ℝ (Fin n)
  let δ := dampingThreshold μ
  have hS_meas : MeasurableSet {ξ : E | δ < ‖ξ‖} :=
    measurableSet_lt measurable_const continuous_norm.measurable
  filter_upwards [ae_restrict_of_ae
      (angularFourier_h1ToLp_waveSol (μ := μ) (by linarith : 0 ≤ μ) ht u₀ u₁),
    ae_restrict_of_ae (coeFn_angularFourier_of_integrable hu₀),
    ae_restrict_of_ae (coeFn_angularFourier_of_integrable hu₁),
    ae_restrict_mem hS_meas] with ξ hw hw₀ hw₁ (hξδ : δ < ‖ξ‖)
  have hξpos : 0 < ‖ξ‖ := (dampingThreshold_pos hμ).trans hξδ
  have hosc : μ * Real.log (1 + ‖ξ‖) < 2 * ‖ξ‖ := by linarith [mu_log_sub_two_mul_neg hμ hξδ]
  have hlog_nn : 0 ≤ Real.log (1 + ‖ξ‖) := Real.log_nonneg (by linarith)
  have hdiv_lt : μ * Real.log (1 + ‖ξ‖) / ‖ξ‖ < 2 := (div_lt_iff₀ hξpos).mpr hosc
  have hdiv_nn : 0 ≤ μ * Real.log (1 + ‖ξ‖) / ‖ξ‖ := div_nonneg (by positivity) hξpos.le
  have h4 : 0 < 4 - (μ * Real.log (1 + ‖ξ‖) / ‖ξ‖) ^ 2 := by nlinarith
  set S := ‖ξ‖ * Real.sqrt (4 - (μ * Real.log (1 + ‖ξ‖) / ‖ξ‖) ^ 2)
  have hS_pos : 0 < S := mul_pos hξpos (Real.sqrt_pos.mpr h4)
  have hsol1 : |odeSol1 μ ‖ξ‖ t| ≤ t * (1 + ‖ξ‖) ^ (-(t * μ / 2)) := by
    rw [odeSol1_eq_osc (by linarith) hξpos hosc]
    have hrew : (1 + ‖ξ‖) ^ (-(t * μ / 2)) * (2 / S) * Real.sin (S / 2 * t) =
        (1 + ‖ξ‖) ^ (-(t * μ / 2)) * t * (Real.sin (S / 2 * t) / (S / 2 * t)) := by
      rcases ht.eq_or_lt with rfl | _
      · simp
      · field_simp
    rw [hrew, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
      abs_of_nonneg ht]
    exact (mul_le_mul_of_nonneg_left (abs_sin_div_le_one _) (by positivity)).trans_eq (by ring)
  have hsol0 : |odeSol0 μ ‖ξ‖ t| ≤ (1 + ‖ξ‖) ^ (-(t * μ / 2)) * (1 + μ / 2 * t * ‖ξ‖) := by
    rw [odeSol0_eq_osc (by linarith) hξpos hosc]
    have hterm : μ * Real.log (1 + ‖ξ‖) / S * Real.sin (S / 2 * t) =
        (μ / 2 * t * Real.log (1 + ‖ξ‖)) * (Real.sin (S / 2 * t) / (S / 2 * t)) := by
      rcases ht.eq_or_lt with rfl | _
      · simp
      · field_simp
    rw [hterm, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    have hcoef_nn : 0 ≤ μ / 2 * t * Real.log (1 + ‖ξ‖) := by positivity
    have hsin : μ / 2 * t * Real.log (1 + ‖ξ‖) * |Real.sin (S / 2 * t) / (S / 2 * t)| ≤
        μ / 2 * t * ‖ξ‖ := by
      calc
        μ / 2 * t * Real.log (1 + ‖ξ‖) * |Real.sin (S / 2 * t) / (S / 2 * t)| ≤
            μ / 2 * t * Real.log (1 + ‖ξ‖) * 1 :=
          mul_le_mul_of_nonneg_left (abs_sin_div_le_one _) hcoef_nn
        _ ≤ μ / 2 * t * ‖ξ‖ := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left (log_one_add_le_self hξpos.le) (by positivity)
    have habs : |Real.cos (S / 2 * t) + (μ / 2 * t * Real.log (1 + ‖ξ‖)) *
        (Real.sin (S / 2 * t) / (S / 2 * t))| ≤ 1 + μ / 2 * t * ‖ξ‖ := by
      refine (abs_add_le _ _).trans (add_le_add (Real.abs_cos_le_one _) ?_)
      rwa [abs_mul, abs_of_nonneg hcoef_nn]
    exact mul_le_mul_of_nonneg_left habs (Real.rpow_nonneg (by positivity) _)
  rw [hw, hw₀, hw₁]
  have htri := norm_add_le
    ((odeSol0 μ ‖ξ‖ t : ℂ) * angularFourierIntegral (h1ToLp n u₀ : E → ℂ) ξ)
    ((odeSol1 μ ‖ξ‖ t : ℂ) * angularFourierIntegral (u₁ : E → ℂ) ξ)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs] at htri
  calc
    ‖(odeSol0 μ ‖ξ‖ t : ℂ) * angularFourierIntegral (h1ToLp n u₀ : E → ℂ) ξ +
        (odeSol1 μ ‖ξ‖ t : ℂ) * angularFourierIntegral (u₁ : E → ℂ) ξ‖ ≤
        |odeSol0 μ ‖ξ‖ t| * N₀ + |odeSol1 μ ‖ξ‖ t| * N₁ :=
      htri.trans (add_le_add
        (mul_le_mul_of_nonneg_left (norm_angularFourierIntegral_le hu₀ ξ) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (norm_angularFourierIntegral_le hu₁ ξ) (abs_nonneg _)))
    _ ≤ ((1 + ‖ξ‖) ^ (-(t * μ / 2)) * (1 + μ / 2 * t * ‖ξ‖)) * N₀ +
        (t * (1 + ‖ξ‖) ^ (-(t * μ / 2))) * N₁ :=
      add_le_add (mul_le_mul_of_nonneg_right hsol0 (integral_nonneg fun _ ↦ norm_nonneg _))
        (mul_le_mul_of_nonneg_right hsol1 (integral_nonneg fun _ ↦ norm_nonneg _))
    _ = (1 + ‖ξ‖) ^ (-(t * μ / 2)) * (N₀ + t * N₁ + μ / 2 * t * ‖ξ‖ * N₀) := by ring

/-- Supercritical (`μ > 2`, `n ≥ 1`) high-frequency exponential decay on `{ξ | δ ≤ ‖ξ‖}`:
`∫_{|ξ| ≥ δ} ‖ŵ(t, ξ)‖² dξ ≤ C (‖u₀‖₁² + ‖u₁‖₁²) exp(-α t)` for sufficiently large `t`. -/
theorem lemma33_highFreq_decay {n : ℕ} (hn : 1 ≤ n) {μ : ℝ} (hμ : 2 < μ) :
    ∃ C > 0, ∃ α > 0, ∃ t₀ > 0, ∀ t ≥ t₀,
      ∀ (u₀ : H^{1}(EuclideanSpace ℝ (Fin n)))
        (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        Integrable (h1ToLp n u₀ : EuclideanSpace ℝ (Fin n) → ℂ) volume →
        Integrable (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) volume →
        IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          ‖(angularFourier n (h1ToLp n (waveSol n μ u₀ u₁ t)) :
            EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2) {ξ | dampingThreshold μ ≤ ‖ξ‖} ∧
        ∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | dampingThreshold μ ≤ ‖ξ‖},
          ‖(angularFourier n (h1ToLp n (waveSol n μ u₀ u₁ t)) :
            EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2 ≤
          C * ((∫ x, ‖(h1ToLp n u₀ : EuclideanSpace ℝ (Fin n) → ℂ) x‖) ^ 2 +
            (∫ x, ‖(u₁ : EuclideanSpace ℝ (Fin n) → ℂ) x‖) ^ 2) * Real.exp (-α * t) := by
  let E := EuclideanSpace ℝ (Fin n)
  let δ := dampingThreshold μ
  have hδ : 0 < δ := dampingThreshold_pos hμ
  obtain ⟨_, _, CH0, hCH0, α₀, hα₀, t₀_e, _, _, hhigh0⟩ :=
    radial_one_add_rpow_ball_and_ext hn (by linarith : 0 < μ) hδ (by norm_num : (-1 : ℝ) < 0)
  obtain ⟨_, _, CH2, hCH2, α₂, hα₂, t₂_e, _, _, hhigh2⟩ :=
    radial_one_add_rpow_ball_and_ext hn (by linarith : 0 < μ) hδ (by norm_num : (-1 : ℝ) < 2)
  let α_raw := min α₀ α₂
  have hα_raw : 0 < α_raw := lt_min hα₀ hα₂
  let α := α_raw / 2
  have hα : 0 < α := by positivity
  obtain ⟨C0exp, hC0exp, h0exp⟩ := rpow_mul_exp_neg_le_rpow (k := 0) (p := 0) (α := α) hα
  obtain ⟨C2exp, hC2exp, h2exp⟩ := rpow_mul_exp_neg_le_rpow (k := 2) (p := 0) (α := α) hα
  let C_poly := C0exp + C2exp
  let t₀ := max 1 (max t₀_e t₂_e)
  let C := 3 * (CH0 + CH2 * (μ ^ 2 / 4)) * C_poly
  refine ⟨C, by positivity, α, hα, t₀, by positivity, fun t ht u₀ u₁ hu₀ hu₁ ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_left 1 _).trans ht
  have ht0_le : t₀_e ≤ t := ((le_max_left t₀_e t₂_e).trans (le_max_right 1 _)).trans ht
  have ht2_le : t₂_e ≤ t := ((le_max_right t₀_e t₂_e).trans (le_max_right 1 _)).trans ht
  set N₀ := ∫ x, ‖(h1ToLp n u₀ : E → ℂ) x‖
  set N₁ := ∫ x, ‖(u₁ : E → ℂ) x‖
  let wF := (angularFourier n (h1ToLp n (waveSol n μ u₀ u₁ t)) : E → ℂ)
  have hN₀ : 0 ≤ N₀ := integral_nonneg fun _ ↦ norm_nonneg _
  have hN₁ : 0 ≤ N₁ := integral_nonneg fun _ ↦ norm_nonneg _
  have hwF_int : Integrable (fun ξ : E ↦ ‖wF ξ‖ ^ 2) volume :=
    (Lp.memLp _).integrable_norm_pow two_ne_zero
  refine ⟨hwF_int.integrableOn, ?_⟩
  have hmeas_lt : {ξ : E | δ < ‖ξ‖} =ᵐ[volume] {ξ : E | δ ≤ ‖ξ‖} := by
    rw [ae_eq_set]
    have h1 : {ξ : E | δ < ‖ξ‖} \ {ξ : E | δ ≤ ‖ξ‖} = ∅ := by
      ext ξ
      simp only [Set.mem_sdiff, mem_ofPred_eq, not_le, mem_empty_iff_false, iff_false, not_and]
      intro hlt; linarith
    have h2 : {ξ : E | δ ≤ ‖ξ‖} \ {ξ : E | δ < ‖ξ‖} ⊆ Metric.sphere (0 : E) δ := by
      intro ξ hξ
      simp only [Set.mem_sdiff, mem_ofPred_eq, not_lt] at hξ
      exact mem_sphere_zero_iff_norm.mpr (le_antisymm hξ.2 hξ.1)
    exact ⟨by rw [h1, measure_empty], measure_mono_null h2 (sphere_volume_zero hn δ)⟩
  rw [← setIntegral_congr_set hmeas_lt]
  have hpt_ae := norm_wave_highFreq_ae_le (t := t) hμ (by linarith : 0 ≤ t) u₀ u₁ hu₀ hu₁
  let A : ℝ := 3 * (μ ^ 2 / 4 * t ^ 2 * N₀ ^ 2)
  let B : ℝ := 3 * (N₀ ^ 2 + t ^ 2 * N₁ ^ 2)
  have hsq_ae : ∀ᵐ ξ ∂(volume.restrict {ξ : E | δ < ‖ξ‖} : Measure E),
      ‖wF ξ‖ ^ 2 ≤ A * ((1 + ‖ξ‖) ^ (-μ * t) * ‖ξ‖ ^ (2 : ℝ)) +
        B * ((1 + ‖ξ‖) ^ (-μ * t) * ‖ξ‖ ^ (0 : ℝ)) := by
    filter_upwards [hpt_ae] with ξ hξ
    have h1 : ‖wF ξ‖ ^ 2 ≤
        ((1 + ‖ξ‖) ^ (-(t * μ / 2)) * (N₀ + t * N₁ + μ / 2 * t * ‖ξ‖ * N₀)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hξ 2
    have hpow : ((1 + ‖ξ‖) ^ (-(t * μ / 2))) ^ 2 = (1 + ‖ξ‖) ^ (-μ * t) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    have h3 : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c ↦ by
      nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
    calc
      ‖wF ξ‖ ^ 2 ≤ (1 + ‖ξ‖) ^ (-μ * t) * (N₀ + t * N₁ + μ / 2 * t * ‖ξ‖ * N₀) ^ 2 := by
        refine h1.trans_eq ?_; rw [mul_pow, hpow]
      _ ≤ (1 + ‖ξ‖) ^ (-μ * t) * (3 * (N₀ ^ 2 + (t * N₁) ^ 2 + (μ / 2 * t * ‖ξ‖ * N₀) ^ 2)) :=
        mul_le_mul_of_nonneg_left (h3 _ _ _) (Real.rpow_nonneg (by positivity) _)
      _ = A * ((1 + ‖ξ‖) ^ (-μ * t) * ‖ξ‖ ^ (2 : ℝ)) +
          B * ((1 + ‖ξ‖) ^ (-μ * t) * ‖ξ‖ ^ (0 : ℝ)) := by
        simp only [Real.rpow_two, Real.rpow_zero, A, B]; ring
  obtain ⟨hint0, hle0⟩ := hhigh0 t ht0_le
  obtain ⟨hint2, hle2⟩ := hhigh2 t ht2_le
  have hint0' : IntegrableOn (fun ξ : E ↦ (1 + ‖ξ‖) ^ (-μ * t) * ‖ξ‖ ^ (0 : ℝ)) {ξ | δ < ‖ξ‖} :=
    hint0.mono_set (fun ξ (hξ : δ < ‖ξ‖) ↦ (hξ.le : δ ≤ ‖ξ‖))
  have hint2' : IntegrableOn (fun ξ : E ↦ (1 + ‖ξ‖) ^ (-μ * t) * ‖ξ‖ ^ (2 : ℝ)) {ξ | δ < ‖ξ‖} :=
    hint2.mono_set (fun ξ (hξ : δ < ‖ξ‖) ↦ (hξ.le : δ ≤ ‖ξ‖))
  have hle0' : ∫ ξ in {ξ : E | δ < ‖ξ‖}, (1 + ‖ξ‖) ^ (-μ * t) * ‖ξ‖ ^ (0 : ℝ) ≤
      CH0 * Real.exp (-α₀ * t) := by
    rw [setIntegral_congr_set hmeas_lt]; exact hle0
  have hle2' : ∫ ξ in {ξ : E | δ < ‖ξ‖}, (1 + ‖ξ‖) ^ (-μ * t) * ‖ξ‖ ^ (2 : ℝ) ≤
      CH2 * Real.exp (-α₂ * t) := by
    rw [setIntegral_congr_set hmeas_lt]; exact hle2
  obtain ⟨_, hbd⟩ := integrableOn_and_setIntegral_le_combo hwF_int.aestronglyMeasurable
    (fun _ ↦ sq_nonneg _) (by positivity : 0 ≤ A) (by positivity : 0 ≤ B) hsq_ae
    hint2' hle2' hint0' hle0'
  have hexp0 : Real.exp (-α₀ * t) ≤ Real.exp (-α_raw * t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left α₀ α₂)) (by linarith))
  have hexp2 : Real.exp (-α₂ * t) ≤ Real.exp (-α_raw * t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right α₀ α₂)) (by linarith))
  have ht1_sq : 1 ≤ t ^ 2 := by nlinarith
  have hA_le : A ≤ 3 * (μ ^ 2 / 4) * (N₀ ^ 2 + N₁ ^ 2) * (1 + t ^ 2) := by
    have h1 : t ^ 2 * N₀ ^ 2 ≤ (N₀ ^ 2 + N₁ ^ 2) * (1 + t ^ 2) := by
      have : 0 ≤ N₀ ^ 2 + t ^ 2 * N₁ ^ 2 + N₁ ^ 2 := by positivity
      linarith
    have h2 : 0 ≤ 3 * (μ ^ 2 / 4) := by positivity
    have := mul_le_mul_of_nonneg_left h1 h2
    dsimp only [A]; linarith
  have hB_le : B ≤ 3 * (N₀ ^ 2 + N₁ ^ 2) * (1 + t ^ 2) := by
    have hdiff : 3 * (N₀ ^ 2 + N₁ ^ 2) * (1 + t ^ 2) - B = 3 * (N₀ ^ 2 * t ^ 2 + N₁ ^ 2) := by
      dsimp only [B]; ring
    have hnn : 0 ≤ 3 * (N₀ ^ 2 * t ^ 2 + N₁ ^ 2) := by positivity
    linarith
  have h1t_exp : (1 + t ^ 2) * Real.exp (-α_raw * t) ≤ C_poly * Real.exp (-α * t) := by
    have h0e : Real.exp (-α * t) ≤ C0exp := by simpa using h0exp t ht1
    have h2e : t ^ 2 * Real.exp (-α * t) ≤ C2exp := by simpa using h2exp t ht1
    have he_split : Real.exp (-α_raw * t) = Real.exp (-α * t) * Real.exp (-α * t) := by
      rw [← Real.exp_add]; congr 1; dsimp only [α]; ring
    rw [he_split]
    calc
      (1 + t ^ 2) * (Real.exp (-α * t) * Real.exp (-α * t)) =
          (Real.exp (-α * t) + t ^ 2 * Real.exp (-α * t)) * Real.exp (-α * t) := by ring
      _ ≤ (C0exp + C2exp) * Real.exp (-α * t) :=
        mul_le_mul_of_nonneg_right (add_le_add h0e h2e) (Real.exp_pos _).le
      _ = C_poly * Real.exp (-α * t) := rfl
  calc
    ∫ ξ in {ξ : E | δ < ‖ξ‖}, ‖wF ξ‖ ^ 2 ≤
        A * (CH2 * Real.exp (-α₂ * t)) + B * (CH0 * Real.exp (-α₀ * t)) := hbd
    _ ≤ (3 * (μ ^ 2 / 4) * (N₀ ^ 2 + N₁ ^ 2) * (1 + t ^ 2)) * (CH2 * Real.exp (-α_raw * t)) +
        (3 * (N₀ ^ 2 + N₁ ^ 2) * (1 + t ^ 2)) * (CH0 * Real.exp (-α_raw * t)) :=
      add_le_add
        (mul_le_mul hA_le (mul_le_mul_of_nonneg_left hexp2 hCH2.le) (by positivity) (by positivity))
        (mul_le_mul hB_le (mul_le_mul_of_nonneg_left hexp0 hCH0.le) (by positivity) (by positivity))
    _ = 3 * (CH0 + CH2 * (μ ^ 2 / 4)) * (N₀ ^ 2 + N₁ ^ 2) *
        ((1 + t ^ 2) * Real.exp (-α_raw * t)) := by ring
    _ ≤ 3 * (CH0 + CH2 * (μ ^ 2 / 4)) * (N₀ ^ 2 + N₁ ^ 2) * (C_poly * Real.exp (-α * t)) :=
      mul_le_mul_of_nonneg_left h1t_exp (by positivity)
    _ = C * (N₀ ^ 2 + N₁ ^ 2) * Real.exp (-α * t) := by dsimp only [C]; ring

/-! ### **Theorem 1.3**: Supercritical Asymptotic Profile (`μ > 2`) -/

private lemma toReal_eLpNorm_two_eq_sqrt_setIntegral {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf_meas : AEStronglyMeasurable f volume)
    (hf_sq : IntegrableOn (fun ξ ↦ ‖f ξ‖ ^ 2) S volume) :
    (eLpNorm f 2 (volume.restrict S)).toReal = Real.sqrt (∫ ξ in S, ‖f ξ‖ ^ 2) := by
  have hmem : MemLp f 2 (volume.restrict S) :=
    (memLp_two_iff_integrable_sq_norm hf_meas.restrict).mpr hf_sq
  rw [← Lp.norm_toLp (f := f) (p := 2) (μ := volume.restrict S) hmem,
    ← Real.sqrt_sq (norm_nonneg _), hmem.norm_toLp_sq]

private lemma integrableOn_and_setIntegral_norm_sub_sq_le {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {f g : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf_meas : AEStronglyMeasurable f volume) (hg_meas : AEStronglyMeasurable g volume)
    (hf_int : IntegrableOn (fun ξ ↦ ‖f ξ‖ ^ 2) S)
    (hg_int : IntegrableOn (fun ξ ↦ ‖g ξ‖ ^ 2) S) :
    IntegrableOn (fun ξ ↦ ‖f ξ - g ξ‖ ^ 2) S ∧
      ∫ ξ in S, ‖f ξ - g ξ‖ ^ 2 ≤
        2 * (∫ ξ in S, ‖f ξ‖ ^ 2) + 2 * (∫ ξ in S, ‖g ξ‖ ^ 2) := by
  have hpt : ∀ ξ, ‖f ξ - g ξ‖ ^ 2 ≤ 2 * ‖f ξ‖ ^ 2 + 2 * ‖g ξ‖ ^ 2 := fun ξ ↦ by
    have htri : ‖f ξ - g ξ‖ ≤ ‖f ξ‖ + ‖g ξ‖ := norm_sub_le _ _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖f ξ‖ - ‖g ξ‖)]
  have hdom : IntegrableOn (fun ξ ↦ 2 * ‖f ξ‖ ^ 2 + 2 * ‖g ξ‖ ^ 2) S :=
    (hf_int.const_mul 2).add (hg_int.const_mul 2)
  have hint : IntegrableOn (fun ξ ↦ ‖f ξ - g ξ‖ ^ 2) S := by
    refine hdom.mono' ((hf_meas.sub hg_meas).norm.pow 2).restrict ?_
    filter_upwards with ξ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt ξ
  refine ⟨hint, ?_⟩
  have hmono : ∫ ξ in S, ‖f ξ - g ξ‖ ^ 2 ≤ ∫ ξ in S, 2 * ‖f ξ‖ ^ 2 + 2 * ‖g ξ‖ ^ 2 :=
    integral_mono hint hdom hpt
  calc
    ∫ ξ in S, ‖f ξ - g ξ‖ ^ 2 ≤ ∫ ξ in S, 2 * ‖f ξ‖ ^ 2 + 2 * ‖g ξ‖ ^ 2 := hmono
    _ = (∫ ξ in S, 2 * ‖f ξ‖ ^ 2) + ∫ ξ in S, 2 * ‖g ξ‖ ^ 2 :=
      integral_add (hf_int.const_mul 2) (hg_int.const_mul 2)
    _ = 2 * (∫ ξ in S, ‖f ξ‖ ^ 2) + 2 * (∫ ξ in S, ‖g ξ‖ ^ 2) := by
      rw [integral_const_mul, integral_const_mul]

private lemma sum_sq_four_le {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    b ^ 2 + d ^ 2 ≤ (a + b + c + d) ^ 2 ∧ a ^ 2 + c ^ 2 + d ^ 2 ≤ (a + b + c + d) ^ 2 := by
  have hexp : (a + b + c + d) ^ 2 =
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 +
        2 * (a * b + a * c + a * d + b * c + b * d + c * d) := by ring
  have hnn : 0 ≤ 2 * (a * b + a * c + a * d + b * c + b * d + c * d) := by positivity
  exact ⟨by nlinarith [sq_nonneg a, sq_nonneg c], by nlinarith [sq_nonneg b]⟩

private lemma le_sq_max_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ≤ (max (Real.sqrt x) (Real.sqrt y)) ^ 2 ∧ y ≤ (max (Real.sqrt x) (Real.sqrt y)) ^ 2 :=
  ⟨(Real.sq_sqrt hx).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2),
    (Real.sq_sqrt hy).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2)⟩

private lemma sq_add_sq_le_add_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ 2 + b ^ 2 ≤ (a + b) ^ 2 := by nlinarith

/-- Supercritical (`μ > 2`, `n ≥ 1`) asymptotic `L²` profile theorem with threshold
`δ = dampingThreshold μ`: for initial data `u₀ ∈ H¹(ℝⁿ) ∩ L¹(ℝⁿ)` and
`u₁ ∈ L²(ℝⁿ) ∩ L^{1,1}(ℝⁿ)`, the mild solution `u` satisfies
`‖û(t, ·) - ν(t, ·)‖_{L²(|ξ| ≤ δ)} ≤ C (‖u₀‖₂ + ‖u₀‖₁ + ‖u₁‖₂ + ‖u₁‖_{1,1}) t^{-n/2}` and
`‖û(t, ·)‖_{L²(|ξ| ≥ δ)} ≤ C (‖u₀‖₁ + ‖u₁‖₁) exp(-α t)` for all `t ≥ t₀`. -/
theorem theorem_1_3_supercritical_profile {n : ℕ} (hn : 1 ≤ n) {μ : ℝ} (hμ : 2 < μ) :
    ∃ C > 0, ∃ α > 0, ∃ t₀ > 0, ∀ t ≥ t₀,
      ∀ (u₀ : H^{1}(EuclideanSpace ℝ (Fin n)))
        (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        Integrable (h1ToLp n u₀ : EuclideanSpace ℝ (Fin n) → ℂ) volume →
        Integrable (fun x ↦ (1 + ‖x‖) * ‖(u₁ : EuclideanSpace ℝ (Fin n) → ℂ) x‖) volume →
        (let δ := dampingThreshold μ
        let P₁ := dataMass (u₁ : EuclideanSpace ℝ (Fin n) → ℂ)
        let wF := (angularFourier n (h1ToLp n (waveSol n μ u₀ u₁ t)) :
          EuclideanSpace ℝ (Fin n) → ℂ)
        (eLpNorm (fun ξ ↦ wF ξ - nuDiffProfile μ t P₁ ξ) 2
            (volume.restrict (Metric.closedBall 0 δ))).toReal ≤
          C * (‖h1ToLp n u₀‖ + (∫ x, ‖(h1ToLp n u₀ : EuclideanSpace ℝ (Fin n) → ℂ) x‖) +
            ‖u₁‖ + weightedL1Norm (u₁ : EuclideanSpace ℝ (Fin n) → ℂ)) * t ^ (-(n : ℝ) / 2) ∧
        (eLpNorm wF 2 (volume.restrict {ξ | δ ≤ ‖ξ‖})).toReal ≤
          C * ((∫ x, ‖(h1ToLp n u₀ : EuclideanSpace ℝ (Fin n) → ℂ) x‖) +
            ∫ x, ‖(u₁ : EuclideanSpace ℝ (Fin n) → ℂ) x‖) * Real.exp (-α * t)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let δ := dampingThreshold μ
  obtain ⟨δ₁, hδ₁, C_low, hC_low, hlow⟩ := lemma32_lowFreq_error hn hμ
  obtain ⟨C_mw, hC_mw, α_mw, hα_mw, hmw⟩ := middleFreq_wave_decay (n := n) hμ hδ₁.1
  obtain ⟨C_mn, hC_mn, α_mn, hα_mn, hmn⟩ := middleFreq_nuDiff_decay (n := n) hμ hδ₁.1
  obtain ⟨C_hi, hC_hi, α_hi, hα_hi, t_hi, ht_hi, hhi⟩ := lemma33_highFreq_decay hn hμ
  let α_m := min α_mw α_mn
  have hα_m : 0 < α_m := lt_min hα_mw hα_mn
  obtain ⟨C_exp, _, hexp_poly⟩ := rpow_mul_exp_neg_le_rpow (k := 0) (p := n) (α := α_m) hα_m
  let C_sq_low := C_low + 2 * (C_mw + C_mn) * C_exp
  let α := α_hi / 2
  have hα : 0 < α := by positivity
  let t₀ := max 1 t_hi
  let C := max (Real.sqrt C_sq_low) (Real.sqrt C_hi)
  refine ⟨C, lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) (le_max_left _ _),
    α, hα, t₀, by positivity, fun t ht u₀ u₁ hu₀ hu₁ ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_left 1 t_hi).trans ht
  have ht_hi_le : t_hi ≤ t := (le_max_right 1 t_hi).trans ht
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hu₁_L1 : Integrable (u₁ : E → ℂ) volume :=
    integrable_of_integrable_weightedL1 (Lp.aestronglyMeasurable u₁) hu₁
  set P₁ := dataMass (u₁ : E → ℂ)
  set D₀ := ∫ x, ‖(h1ToLp n u₀ : E → ℂ) x‖
  set D₁ := weightedL1Norm (u₁ : E → ℂ)
  set N₁ := ∫ x, ‖(u₁ : E → ℂ) x‖
  let wF := (angularFourier n (h1ToLp n (waveSol n μ u₀ u₁ t)) : E → ℂ)
  have hD₀ : 0 ≤ D₀ := integral_nonneg fun _ ↦ norm_nonneg _
  have hD₁ : 0 ≤ D₁ := weightedL1Norm_nonneg _
  have hN₁ : 0 ≤ N₁ := integral_nonneg fun _ ↦ norm_nonneg _
  have hP₁_sq : ‖P₁‖ ^ 2 ≤ D₁ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_dataMass_le_weightedL1 hu₁) 2
  obtain ⟨hint_low, hbd_low⟩ := hlow t htpos u₀ u₁ hu₀ hu₁
  obtain ⟨hint_mw, hbd_mw⟩ := hmw t htpos.le u₀ u₁
  obtain ⟨hint_mn, hbd_mn⟩ := hmn t ht1 P₁
  obtain ⟨hint_hi, hbd_hi⟩ := hhi t ht_hi_le u₀ u₁ hu₀ hu₁_L1
  let B₁ : Set E := Metric.closedBall 0 δ₁
  let A_m : Set E := {ξ | δ₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ δ}
  have hcov : Metric.closedBall (0 : E) δ = B₁ ∪ A_m := by
    ext ξ; simp only [B₁, A_m, mem_closedBall_zero_iff, mem_union, mem_ofPred_eq]
    exact ⟨fun hle ↦ (le_or_gt ‖ξ‖ δ₁).elim Or.inl fun h1 ↦ Or.inr ⟨h1.le, hle⟩,
      fun h ↦ h.elim (fun h1 ↦ h1.trans hδ₁.2) And.right⟩
  have hdisj : AEDisjoint volume B₁ A_m := by
    rw [AEDisjoint]
    have hsub : B₁ ∩ A_m ⊆ Metric.sphere (0 : E) δ₁ := fun ξ hξ ↦ by
      simp only [B₁, A_m, mem_inter_iff, mem_closedBall_zero_iff, mem_ofPred_eq,
        mem_sphere_zero_iff_norm] at hξ ⊢
      exact le_antisymm hξ.1 hξ.2.1
    exact measure_mono_null hsub (sphere_volume_zero hn δ₁)
  have hAm_meas : MeasurableSet A_m :=
    (measurableSet_le measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  obtain ⟨hint_diff_Am, hAm_bd⟩ := integrableOn_and_setIntegral_norm_sub_sq_le
    (Lp.aestronglyMeasurable _) (measurable_nuDiffProfile μ t P₁).aestronglyMeasurable
    hint_mw hint_mn
  have hint_diff_ball :
      IntegrableOn (fun ξ : E ↦ ‖wF ξ - nuDiffProfile μ t P₁ ξ‖ ^ 2) (Metric.closedBall 0 δ) := by
    rw [hcov]; exact hint_low.union hint_diff_Am
  have hdiff_split :
      ∫ ξ in Metric.closedBall (0 : E) δ, ‖wF ξ - nuDiffProfile μ t P₁ ξ‖ ^ 2 =
        (∫ ξ in B₁, ‖wF ξ - nuDiffProfile μ t P₁ ξ‖ ^ 2) +
          ∫ ξ in A_m, ‖wF ξ - nuDiffProfile μ t P₁ ξ‖ ^ 2 := by
    rw [hcov]; exact setIntegral_union₀ hdisj hAm_meas.nullMeasurableSet hint_low hint_diff_Am
  have hexp_t : Real.exp (-α_m * t) ≤ C_exp * t ^ (-(n : ℝ)) := by simpa using hexp_poly t ht1
  have hm_sum : 2 * (∫ ξ in A_m, ‖wF ξ‖ ^ 2) + 2 * (∫ ξ in A_m, ‖nuDiffProfile μ t P₁ ξ‖ ^ 2) ≤
      2 * (C_mw + C_mn) * C_exp * (‖h1ToLp n u₀‖ ^ 2 + ‖u₁‖ ^ 2 + D₁ ^ 2) * t ^ (-(n : ℝ)) := by
    have he1 : Real.exp (-α_mw * t) ≤ Real.exp (-α_m * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) htpos.le)
    have he2 : Real.exp (-α_mn * t) ≤ Real.exp (-α_m * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) htpos.le)
    have hmw' : ∫ ξ in A_m, ‖wF ξ‖ ^ 2 ≤
        C_mw * (‖h1ToLp n u₀‖ ^ 2 + ‖u₁‖ ^ 2 + D₁ ^ 2) * Real.exp (-α_m * t) :=
      hbd_mw.trans (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg D₁]) hC_mw.le)
        he1 (Real.exp_pos _).le (by positivity))
    have hmn' : ∫ ξ in A_m, ‖nuDiffProfile μ t P₁ ξ‖ ^ 2 ≤
        C_mn * (‖h1ToLp n u₀‖ ^ 2 + ‖u₁‖ ^ 2 + D₁ ^ 2) * Real.exp (-α_m * t) :=
      hbd_mn.trans (mul_le_mul (mul_le_mul_of_nonneg_left
        (by linarith [sq_nonneg ‖h1ToLp n u₀‖, sq_nonneg ‖u₁‖]) hC_mn.le)
        he2 (Real.exp_pos _).le (by positivity))
    calc
      2 * (∫ ξ in A_m, ‖wF ξ‖ ^ 2) + 2 * (∫ ξ in A_m, ‖nuDiffProfile μ t P₁ ξ‖ ^ 2) ≤
          2 * (C_mw + C_mn) * (‖h1ToLp n u₀‖ ^ 2 + ‖u₁‖ ^ 2 + D₁ ^ 2) * Real.exp (-α_m * t) := by
        linarith
      _ ≤ 2 * (C_mw + C_mn) * (‖h1ToLp n u₀‖ ^ 2 + ‖u₁‖ ^ 2 + D₁ ^ 2) *
          (C_exp * t ^ (-(n : ℝ))) := mul_le_mul_of_nonneg_left hexp_t (by positivity)
      _ = 2 * (C_mw + C_mn) * C_exp * (‖h1ToLp n u₀‖ ^ 2 + ‖u₁‖ ^ 2 + D₁ ^ 2) *
          t ^ (-(n : ℝ)) := by ring
  set N_sum := ‖h1ToLp n u₀‖ + D₀ + ‖u₁‖ + D₁
  have hN_sum : 0 ≤ N_sum := by positivity
  have hsq_sum_le := sum_sq_four_le (norm_nonneg (h1ToLp n u₀)) hD₀ (norm_nonneg u₁) hD₁
  obtain ⟨hC_sq_low, hC_sq_hi⟩ := le_sq_max_sqrt (by positivity : 0 ≤ C_sq_low) hC_hi.le
  have hball_sq_bd :
      ∫ ξ in Metric.closedBall (0 : E) δ, ‖wF ξ - nuDiffProfile μ t P₁ ξ‖ ^ 2 ≤
        C ^ 2 * N_sum ^ 2 * t ^ (-(n : ℝ)) := by
    have h1 : C_low * (D₀ ^ 2 + D₁ ^ 2) * t ^ (-(n : ℝ)) ≤
        C_low * N_sum ^ 2 * t ^ (-(n : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_sum_le.1 hC_low.le)
        (Real.rpow_nonneg htpos.le _)
    have h2 : 2 * (C_mw + C_mn) * C_exp * (‖h1ToLp n u₀‖ ^ 2 + ‖u₁‖ ^ 2 + D₁ ^ 2) *
          t ^ (-(n : ℝ)) ≤ 2 * (C_mw + C_mn) * C_exp * N_sum ^ 2 * t ^ (-(n : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_sum_le.2 (by positivity))
        (Real.rpow_nonneg htpos.le _)
    have h3 : C_sq_low * N_sum ^ 2 * t ^ (-(n : ℝ)) ≤ C ^ 2 * N_sum ^ 2 * t ^ (-(n : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_sq_low (sq_nonneg _))
        (Real.rpow_nonneg htpos.le _)
    calc
      ∫ ξ in Metric.closedBall (0 : E) δ, ‖wF ξ - nuDiffProfile μ t P₁ ξ‖ ^ 2 =
          (∫ ξ in B₁, ‖wF ξ - nuDiffProfile μ t P₁ ξ‖ ^ 2) +
            ∫ ξ in A_m, ‖wF ξ - nuDiffProfile μ t P₁ ξ‖ ^ 2 := hdiff_split
      _ ≤ C_low * (D₀ ^ 2 + D₁ ^ 2) * t ^ (-(n : ℝ)) +
          2 * (C_mw + C_mn) * C_exp * (‖h1ToLp n u₀‖ ^ 2 + ‖u₁‖ ^ 2 + D₁ ^ 2) *
            t ^ (-(n : ℝ)) := add_le_add hbd_low (hAm_bd.trans hm_sum)
      _ ≤ C_low * N_sum ^ 2 * t ^ (-(n : ℝ)) +
          2 * (C_mw + C_mn) * C_exp * N_sum ^ 2 * t ^ (-(n : ℝ)) := add_le_add h1 h2
      _ = C_sq_low * N_sum ^ 2 * t ^ (-(n : ℝ)) := by dsimp only [C_sq_low]; ring
      _ ≤ C ^ 2 * N_sum ^ 2 * t ^ (-(n : ℝ)) := h3
  have hhi_sq_bd : ∫ ξ in {ξ : E | δ ≤ ‖ξ‖}, ‖wF ξ‖ ^ 2 ≤
      C ^ 2 * (D₀ + N₁) ^ 2 * Real.exp (-2 * α * t) := by
    have h2α : -α_hi * t = -2 * α * t := by dsimp only [α]; ring
    have hsum : D₀ ^ 2 + N₁ ^ 2 ≤ (D₀ + N₁) ^ 2 := sq_add_sq_le_add_sq hD₀ hN₁
    calc
      ∫ ξ in {ξ : E | δ ≤ ‖ξ‖}, ‖wF ξ‖ ^ 2 ≤ C_hi * (D₀ ^ 2 + N₁ ^ 2) * Real.exp (-α_hi * t) :=
        hbd_hi
      _ ≤ C ^ 2 * (D₀ + N₁) ^ 2 * Real.exp (-2 * α * t) := by
        rw [h2α]
        exact mul_le_mul_of_nonneg_right (mul_le_mul hC_sq_hi hsum (by positivity) (sq_nonneg _))
          (Real.exp_pos _).le
  have hmeas_diff : AEStronglyMeasurable (fun ξ : E ↦ wF ξ - nuDiffProfile μ t P₁ ξ) volume :=
    (Lp.aestronglyMeasurable _).sub (measurable_nuDiffProfile μ t P₁).aestronglyMeasurable
  constructor
  · rw [toReal_eLpNorm_two_eq_sqrt_setIntegral hmeas_diff hint_diff_ball]
    have hsqrt_t : Real.sqrt (t ^ (-(n : ℝ))) = t ^ (-(n : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul htpos.le]; congr 1; ring
    refine (Real.sqrt_le_sqrt hball_sq_bd).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity), Real.sqrt_sq hN_sum, hsqrt_t]
  · rw [toReal_eLpNorm_two_eq_sqrt_setIntegral (Lp.aestronglyMeasurable _) hint_hi]
    have hsqrt_e : Real.sqrt (Real.exp (-2 * α * t)) = Real.exp (-α * t) := by
      rw [show -2 * α * t = (-α * t) + (-α * t) by ring, Real.exp_add, Real.sqrt_mul_self
        (Real.exp_pos _).le]
    refine (Real.sqrt_le_sqrt hhi_sq_bd).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity), Real.sqrt_sq (add_nonneg hD₀ hN₁), hsqrt_e]

end Papers.arxiv_2209_10154

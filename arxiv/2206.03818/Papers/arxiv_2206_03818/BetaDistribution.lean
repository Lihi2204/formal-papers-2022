module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Balcerek, Krzysztof Burnecki,
   Samudrajit Thapa, Agnieszka Wyłomańska, Aleksei Chechkin, "Fractional Brownian motion with
   random Hurst exponent: accelerating diffusion and persistence transitions", arXiv:2206.03818
   (v1), https://arxiv.org/abs/2206.03818v1, DOI: https://doi.org/10.1063/5.0101913. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2206_03818.GeneralFbmre

import PaperLib.Probability.Distributions.BetaDensity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Beta Hurst Exponent Distributions on `(0, 1)` and `[H₁, H₂]` for FBMRE

Exact formulas and short-time and long-time MSD asymptotics for fractional Brownian motion with
random Hurst exponent (FBMRE) when the random Hurst exponent `ℋ` follows a Beta distribution on
`(0, 1)` or a scaled Beta distribution on `[H₁, H₂]` (`0 < H₁ < H₂ < 1`) with shape parameters
`α > 0` and `β > 0`, under standard Lean axioms. The Appendix D increment ACVF asymptotics on
`[H₁, H₂]` live in `Papers/arxiv_2206_03818/BetaACVFAsymptotics.lean`.

## Main declarations

* `Papers.arxiv_2206_03818.kummerM_series_eq`,
  `Papers.arxiv_2206_03818.kummerM_tendsto_atTop`,
  `Papers.arxiv_2206_03818.kummerM_transformation`:
  Kummer confluent hypergeometric power series, large-argument asymptotic, and Kummer
  transformation recalled for Appendix C.
* `Papers.arxiv_2206_03818.isProbabilityMeasure_betaUnitHurstMeasure`,
  `betaUnitHurstMeasure_compl_Ioo_eq_zero`, `betaUnitHurstMeasure_mgf`,
  `betaUnitHurstMeasure_fbmrePDF`, `betaUnitHurstMeasure_fbmreMSD`,
  `betaUnitHurstMeasure_fbmreMSD_tendsto_nhdsGT_zero`,
  `betaUnitHurstMeasure_fbmreMSD_tendsto_atTop`, `betaUnitHurstMeasure_fbmreACVF`:
  Exact probability law, Kummer MGF, marginal PDF, MSD, short-time and long-time MSD
  asymptotics, and increment ACVF for the Beta distribution on `(0, 1)`.
* `Papers.arxiv_2206_03818.isProbabilityMeasure_betaIntervalHurstMeasure`,
  `betaIntervalHurstMeasure_compl_Ioo_eq_zero`,
  `betaIntervalHurstMeasure_compl_Ioo_zero_one_eq_zero`,
  `betaIntervalHurstMeasure_one_one_eq_uniform`, `betaIntervalHurstMeasure_eq_withDensity`,
  `betaIntervalHurstMeasure_mgf`, `betaIntervalHurstMeasure_fbmrePDF`,
  `betaIntervalHurstMeasure_fbmreMSD`,
  `betaIntervalHurstMeasure_fbmreMSD_tendsto_nhdsGT_zero`,
  `betaIntervalHurstMeasure_fbmreMSD_tendsto_atTop`, `betaIntervalHurstMeasure_fbmreACVF`,
  `betaIntervalHurstMeasure_fbmreACVF_zero`:
  Exact probability law, uniform specialization (`α = β = 1`), explicit density representation,
  Kummer MGF, marginal PDF, MSD, short-time and long-time MSD asymptotics, and increment ACVF
  on `[H₁, H₂]`.

## Source correspondence

Compiled source `Chaos_text.tex` (`arXiv:2206.03818v1`):
* Appendix C (`\label{app1}`, ll. 914–960): Kummer series, asymptotic, and transformation; Beta
  law on `(0, 1)`,
  MGF, marginal PDF, MSD, short-time and long-time MSD
  asymptotics, and ACVF.
* Section 3.3 (ll. 369–442): Scaled Beta law on `[H₁, H₂]`, density representation (ll. 378–384),
  MGF, marginal PDF, MSD,
  short-time MSD asymptotic, long-time MSD asymptotic, and ACVF.

## Formalization notes

In `Chaos_text.tex` (`arXiv:2206.03818v1`), `\label{beta_small}` (Section 3.3, l. 417) prints
`Γ(α)` in place of `Γ(β)` in the denominator of the short-time (`t → 0+`) MSD asymptotic on
`[H₁, H₂]`. Here we prove the sharp formula with `Γ(β)`; see `## Formalization Notes` in
`Papers/arxiv_2206_03818/README.md` for full details and counterexample witnesses.
-/

public section

namespace Papers.arxiv_2206_03818

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology

/-! ### Private analytic helpers -/

private lemma add_natCast_ne_zero_of_pos {b : ℝ} (hb : 0 < b) (n : ℕ) : b + n ≠ 0 := by
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma tendsto_two_mul_log_inv_nhdsGT_zero :
    Tendsto (fun t : ℝ ↦ 2 * Real.log (1 / t)) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hinv : Tendsto (fun t : ℝ ↦ t⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    tendsto_inv_nhdsGT_zero
  have hlog : Tendsto (fun t : ℝ ↦ Real.log (1 / t)) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    have hc : Tendsto (Real.log ∘ fun t : ℝ ↦ t⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      Real.tendsto_log_atTop.comp hinv
    simpa only [Function.comp_def, one_div] using hc
  exact hlog.const_mul_atTop zero_lt_two

/-! ### Beta distribution on `(0, 1)` (Appendix C) -/

section BetaUnitInterval

/-- **Power series representation of the Kummer confluent hypergeometric function**
(`\label{F1function}`, Appendix C, l. 922):
`{}_1 F_1(a, b, z) = ∑_{n=0}^∞ ((a)_n / ((b)_n n!)) z^n`. -/
theorem kummerM_series_eq (a b z : ℝ) :
    Real.kummerM a b z =
      ∑' n : ℕ, (ascPochhammer ℝ n).eval a /
        ((ascPochhammer ℝ n).eval b * (n.factorial : ℝ)) * z ^ n := by
  rw [Real.kummerM_def, Complex.kummerM_def]
  have hterm : ∀ n : ℕ,
      (ascPochhammer ℂ n).eval (a : ℂ) /
          ((ascPochhammer ℂ n).eval (b : ℂ) * (n.factorial : ℂ)) * (z : ℂ) ^ n =
        (((ascPochhammer ℝ n).eval a /
          ((ascPochhammer ℝ n).eval b * (n.factorial : ℝ)) * z ^ n : ℝ) : ℂ) := by
    intro n
    have hp : ∀ x : ℝ,
        (ascPochhammer ℂ n).eval (x : ℂ) = (((ascPochhammer ℝ n).eval x : ℝ) : ℂ) := by
      intro x
      induction n with
      | zero => simp [ascPochhammer_zero]
      | succ k ih =>
        rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_natCast, ih, ascPochhammer_succ_right, Polynomial.eval_mul,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast]
        push_cast
        rfl
    rw [hp a, hp b]
    push_cast
    rfl
  simp_rw [hterm]
  rw [← Complex.ofReal_tsum, Complex.ofReal_re]

/-- **Large-argument asymptotic of the Kummer confluent hypergeometric function**
(`\label{sim1}`, Appendix C, l. 937): for `0 < a < b`,
`{}_1 F_1(a, b, z) ~ Γ(b) e^z z^{a - b} / Γ(a)` as `z → ∞`. -/
theorem kummerM_tendsto_atTop {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto
      (fun z : ℝ ↦ Real.kummerM a b z / (Real.Gamma b * Real.exp z * z ^ (a - b) / Real.Gamma a))
      atTop (𝓝 1) := by
  have hb : 0 < b := ha.trans hab
  have hba : 0 < b - a := sub_pos.mpr hab
  have hG_pos : 0 < Real.Gamma b / Real.Gamma a :=
    div_pos (Real.Gamma_pos_of_pos hb) (Real.Gamma_pos_of_pos ha)
  have h_kum := Real.tendsto_rpow_mul_kummerM_neg hba (by linarith : b - a < b)
  rw [show b - (b - a) = a by ring] at h_kum
  have h_div := h_kum.div_const (Real.Gamma b / Real.Gamma a)
  rw [div_self hG_pos.ne'] at h_div
  refine h_div.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  rw [Real.kummerM_kummer_transform a (add_natCast_ne_zero_of_pos hb) z,
    show a - b = -(b - a) by ring, Real.rpow_neg hz.le]
  field_simp [(Real.Gamma_pos_of_pos ha).ne', (Real.Gamma_pos_of_pos hb).ne',
    (Real.exp_pos z).ne', (Real.rpow_pos_of_pos hz (b - a)).ne']

/-- **Kummer's transformation** (`\label{special_function_small}`, Appendix C, l. 941):
for `0 < b`, `{}_1 F_1(a, b, z) = e^z {}_1 F_1(b - a, b, -z)`. -/
theorem kummerM_transformation (a : ℝ) {b : ℝ} (hb : 0 < b) (z : ℝ) :
    Real.kummerM a b z = Real.exp z * Real.kummerM (b - a) b (-z) :=
  Real.kummerM_kummer_transform a (add_natCast_ne_zero_of_pos hb) z

/-- For `0 < α` and `0 < β`, `betaUnitHurstMeasure α β` is a probability measure. -/
theorem isProbabilityMeasure_betaUnitHurstMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsProbabilityMeasure (betaUnitHurstMeasure α β) := by
  rw [betaUnitHurstMeasure_apply]
  exact isProbabilityMeasureBeta hα hβ

/-- The Beta Hurst law on `(0, 1)` assigns zero mass to the complement `(0, 1)ᶜ`. -/
theorem betaUnitHurstMeasure_compl_Ioo_eq_zero (α β : ℝ) :
    betaUnitHurstMeasure α β (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
  rw [betaUnitHurstMeasure_apply]
  exact ae_iff.mp (TauCeti.Probability.ae_mem_Ioo_betaMeasure α β)

/-- **Moment generating function of the Beta distribution on `(0, 1)` (`\label{beta_mgf}`,
l. 918)**: `M_{ℋ₁}(s) = {}_1 F_1(α, α + β, s)`. -/
theorem betaUnitHurstMeasure_mgf {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (s : ℝ) :
    mgf id (betaUnitHurstMeasure α β) s = Real.kummerM α (α + β) s := by
  have hbeta : beta α β = Real.Gamma α * Real.Gamma β / Real.Gamma (α + β) := rfl
  rw [mgf, betaUnitHurstMeasure_apply,
    TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul hα hβ,
    smul_eq_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    Real.kummerM_eq_euler_integral hα (by linarith : α < α + β) s, hbeta]
  have hsub : α + β - α = β := by ring
  rw [hsub, one_div_div]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp only [id_eq, smul_eq_mul]
  ring

/-- **Marginal PDF of FBMRE with Beta distribution on `(0, 1)`** (Appendix C, ll. 927–929). -/
theorem betaUnitHurstMeasure_fbmrePDF {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℝ) {t : ℝ}
    (ht : 0 < t) :
    fbmrePDF (betaUnitHurstMeasure α β) x t =
      (1 / beta α β) * ∫ h in (0 : ℝ)..1,
        h ^ (α - 1) * (1 - h) ^ (β - 1) / Real.sqrt (2 * Real.pi * t ^ (2 * h)) *
          Real.exp (-x ^ 2 / (2 * t ^ (2 * h))) := by
  rw [fbmrePDF_apply, betaUnitHurstMeasure_apply,
    TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul hα hβ,
    smul_eq_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  congr 1
  refine intervalIntegral.integral_congr fun h _ ↦ ?_
  simp only [smul_eq_mul, gaussianPDFReal_def, sub_zero,
    Real.coe_toNNReal _ (Real.rpow_pos_of_pos ht _).le]
  ring

/-- **Mean squared displacement of FBMRE with Beta distribution on `(0, 1)` (`\label{app1_msd}`,
l. 933)**: `𝔼[B_ℋ(t)^2] = {}_1 F_1(α, α + β, 2 log t)`. -/
theorem betaUnitHurstMeasure_fbmreMSD {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (t : ℝ) :
    fbmreMSD (betaUnitHurstMeasure α β) t = Real.kummerM α (α + β) (2 * Real.log t) := by
  rw [fbmreMSD_apply, betaUnitHurstMeasure_mgf hα hβ]

/-- **Short-time (`t → 0+`) MSD asymptotic for Beta distribution on `(0, 1)`
(`\label{beta_small_1}`, l. 945)**: `𝔼[B_ℋ(t)^2] ~ Γ(α + β) / (Γ(β) (2 log(1 / t))^α)`
as `t → 0+`. -/
theorem betaUnitHurstMeasure_fbmreMSD_tendsto_nhdsGT_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Tendsto
      (fun t : ℝ ↦ fbmreMSD (betaUnitHurstMeasure α β) t /
        (Real.Gamma (α + β) / Real.Gamma β / (2 * Real.log (1 / t)) ^ α))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hb : 0 < α + β := add_pos hα hβ
  have hG_pos : 0 < Real.Gamma (α + β) / Real.Gamma β :=
    div_pos (Real.Gamma_pos_of_pos hb) (Real.Gamma_pos_of_pos hβ)
  have h_kum := (Real.tendsto_rpow_mul_kummerM_neg hα (by linarith : α < α + β)).comp
    tendsto_two_mul_log_inv_nhdsGT_zero
  have hsub : α + β - α = β := by ring
  rw [hsub] at h_kum
  have h_div := h_kum.div_const (Real.Gamma (α + β) / Real.Gamma β)
  rw [div_self hG_pos.ne'] at h_div
  refine h_div.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
  dsimp only [Function.comp_def]
  rw [betaUnitHurstMeasure_fbmreMSD hα hβ t, one_div, Real.log_inv,
    show -(2 * -Real.log t) = 2 * Real.log t by ring]
  field_simp [hG_pos.ne']

/-- **Long-time (`t → ∞`) MSD asymptotic for Beta distribution on `(0, 1)` (`\label{beta_large_1}`,
l. 949)**: `𝔼[B_ℋ(t)^2] ~ Γ(α + β) t^2 / (Γ(α) (2 log t)^β)` as `t → ∞`. -/
theorem betaUnitHurstMeasure_fbmreMSD_tendsto_atTop {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Tendsto
      (fun t : ℝ ↦ fbmreMSD (betaUnitHurstMeasure α β) t /
        (Real.Gamma (α + β) / Real.Gamma α * t ^ 2 / (2 * Real.log t) ^ β))
      atTop (nhds 1) := by
  have hb : 0 < α + β := add_pos hα hβ
  have hG_pos : 0 < Real.Gamma (α + β) / Real.Gamma α :=
    div_pos (Real.Gamma_pos_of_pos hb) (Real.Gamma_pos_of_pos hα)
  have h_arg : Tendsto (fun t : ℝ ↦ 2 * Real.log t) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop zero_lt_two
  have h_kum := (Real.tendsto_rpow_mul_kummerM_neg hβ (by linarith : β < α + β)).comp h_arg
  have hsub : α + β - β = α := by ring
  rw [hsub] at h_kum
  have h_div := h_kum.div_const (Real.Gamma (α + β) / Real.Gamma α)
  rw [div_self hG_pos.ne'] at h_div
  refine h_div.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht0
  dsimp only [Function.comp_def]
  rw [betaUnitHurstMeasure_fbmreMSD hα hβ t,
    Real.kummerM_kummer_transform α (add_natCast_ne_zero_of_pos hb) (2 * Real.log t),
    show α + β - α = β by ring, mul_comm 2 (Real.log t), Real.exp_mul, Real.exp_log ht0,
    Real.rpow_two]
  field_simp [hG_pos.ne', (sq_pos_of_pos ht0).ne']

/-- **Increment autocovariance function for Beta distribution on `(0, 1)`
(`\label{acvf_beta_zero_one}`, ll. 952–954)**. -/
theorem betaUnitHurstMeasure_fbmreACVF {α β τ Δ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hτ : 0 < τ) (hΔ : 0 < Δ) (hne : τ ≠ Δ) :
    fbmreACVF (betaUnitHurstMeasure α β) τ Δ =
      (1 / 2 : ℝ) * Real.kummerM α (α + β) (2 * Real.log (τ + Δ)) +
        (1 / 2 : ℝ) * Real.kummerM α (α + β) (2 * Real.log |τ - Δ|) -
        Real.kummerM α (α + β) (2 * Real.log τ) := by
  have : IsProbabilityMeasure (betaUnitHurstMeasure α β) :=
    isProbabilityMeasure_betaUnitHurstMeasure hα hβ
  rw [fbmreACVF_eq_mgf (betaUnitHurstMeasure_compl_Ioo_eq_zero α β) hτ hΔ hne,
    betaUnitHurstMeasure_mgf hα hβ, betaUnitHurstMeasure_mgf hα hβ,
    betaUnitHurstMeasure_mgf hα hβ]
  ring

end BetaUnitInterval

/-! ### Scaled Beta distribution on `[H₁, H₂]` (Section 3.3) -/

section BetaScaledInterval

/-- For `0 < α` and `0 < β`, `betaIntervalHurstMeasure H₁ H₂ α β` is a probability measure. -/
theorem isProbabilityMeasure_betaIntervalHurstMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (H₁ H₂ : ℝ) :
    IsProbabilityMeasure (betaIntervalHurstMeasure H₁ H₂ α β) := by
  rw [betaIntervalHurstMeasure_apply]
  exact isProbabilityMeasure_fourParamBetaMeasure hα hβ H₁ H₂

/-- When `H₁ < H₂`, `betaIntervalHurstMeasure H₁ H₂ α β` assigns zero mass to `(H₁, H₂)ᶜ`. -/
theorem betaIntervalHurstMeasure_compl_Ioo_eq_zero {H₁ H₂ : ℝ} (hH : H₁ < H₂) (α β : ℝ) :
    betaIntervalHurstMeasure H₁ H₂ α β (Set.Ioo H₁ H₂)ᶜ = 0 := by
  rw [betaIntervalHurstMeasure_apply]
  exact ae_iff.mp (ae_mem_Ioo_fourParamBetaMeasure hH)

/-- When `0 ≤ H₁ < H₂ ≤ 1`, `betaIntervalHurstMeasure H₁ H₂ α β` assigns zero mass to `(0, 1)ᶜ`. -/
theorem betaIntervalHurstMeasure_compl_Ioo_zero_one_eq_zero {H₁ H₂ : ℝ}
    (hH₁ : 0 ≤ H₁) (hH : H₁ < H₂) (hH₂ : H₂ ≤ 1) (α β : ℝ) :
    betaIntervalHurstMeasure H₁ H₂ α β (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
  have hsub : Set.Ioo H₁ H₂ ⊆ Set.Ioo (0 : ℝ) 1 :=
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact measure_mono_null (Set.compl_subset_compl.mpr hsub)
    (betaIntervalHurstMeasure_compl_Ioo_eq_zero hH α β)

/-- For `H₁ < H₂` and shape parameters `α = β = 1`, the scaled Beta law on `[H₁, H₂]` coincides
with `uniformHurstMeasure H₁ H₂` (Section 3.3, l. 370). -/
theorem betaIntervalHurstMeasure_one_one_eq_uniform {H₁ H₂ : ℝ} (hH : H₁ < H₂) :
    betaIntervalHurstMeasure H₁ H₂ 1 1 = uniformHurstMeasure H₁ H₂ := by
  have hba : 0 < H₂ - H₁ := sub_pos.mpr hH
  rw [betaIntervalHurstMeasure_apply, fourParamBetaMeasure_def,
    TauCeti.Probability.betaMeasure_one_one,
    TauCeti.Probability.map_uniformMeasure_affine hH,
    TauCeti.Probability.uniformMeasure_eq_smul, uniformHurstMeasure_apply]
  have h_dens : (fun h : ℝ ↦ ENNReal.ofReal (uniformHurstPDF H₁ H₂ h)) =
      (Set.Icc H₁ H₂).indicator (fun _ ↦ (ENNReal.ofReal (H₂ - H₁))⁻¹) := by
    ext h
    by_cases hh : h ∈ Set.Icc H₁ H₂
    · simp [uniformHurstPDF_apply, hh, ENNReal.ofReal_inv_of_pos hba]
    · simp [uniformHurstPDF_apply, hh]
  rw [h_dens, withDensity_indicator measurableSet_Icc, withDensity_const,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]

/-- **Density representation of the scaled Beta Hurst law on `[H₁, H₂]`**
(Section 3.3, ll. 378–384): for `H₁ < H₂`, `betaIntervalHurstMeasure H₁ H₂ α β` has Lebesgue
density `betaIntervalHurstPDF H₁ H₂ α β`. -/
theorem betaIntervalHurstMeasure_eq_withDensity {H₁ H₂ : ℝ} (hH : H₁ < H₂) (α β : ℝ) :
    betaIntervalHurstMeasure H₁ H₂ α β =
      volume.withDensity (fun h ↦ ENNReal.ofReal (betaIntervalHurstPDF H₁ H₂ α β h)) := by
  rw [betaIntervalHurstMeasure_apply, fourParamBetaMeasure_eq_withDensity_ofReal α β hH]
  congr 1
  ext h
  simp only [fourParamBetaPDFReal_def, betaIntervalHurstPDF_apply, Set.indicator, Set.mem_Ioo]

/-- **Moment generating function of the scaled Beta distribution on `[H₁, H₂]`
(`\label{beta_mgf_new}`, ll. 391, 396)**:
`M_ℋ(s) = exp(s H₁) {}_1 F_1(α, α + β, s (H₂ - H₁))`. -/
theorem betaIntervalHurstMeasure_mgf {H₁ H₂ α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (s : ℝ) :
    mgf id (betaIntervalHurstMeasure H₁ H₂ α β) s =
      Real.exp (s * H₁) * Real.kummerM α (α + β) (s * (H₂ - H₁)) := by
  let φ : ℝ → ℝ := fun x ↦ H₁ + (H₂ - H₁) * x
  have hmeas : Measurable φ := by fun_prop
  have hexp_cont : Continuous (fun (x : ℝ) ↦ Real.exp (s * id x)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  rw [betaIntervalHurstMeasure_apply, fourParamBetaMeasure_def,
    mgf_map hmeas.aemeasurable hexp_cont.aestronglyMeasurable,
    ← betaUnitHurstMeasure_mgf hα hβ (s * (H₂ - H₁)),
    mgf, mgf, betaUnitHurstMeasure_apply, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [Function.comp_def, id_eq, φ]
  rw [← Real.exp_add]
  congr 1
  ring

/-- **Marginal PDF of FBMRE with scaled Beta distribution on `[H₁, H₂]`**
(Section 3.3, ll. 405–408). -/
theorem betaIntervalHurstMeasure_fbmrePDF {H₁ H₂ α β : ℝ} (hH : H₁ < H₂) (hα : 0 < α)
    (hβ : 0 < β) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    fbmrePDF (betaIntervalHurstMeasure H₁ H₂ α β) x t =
      (∫ h in H₁..H₂,
        (h - H₁) ^ (α - 1) * (H₂ - h) ^ (β - 1) * Real.exp (-x ^ 2 / (2 * t ^ (2 * h))) /
          Real.sqrt (2 * Real.pi * t ^ (2 * h))) *
        (1 / ((H₂ - H₁) ^ (α + β - 1) * beta α β)) := by
  have hba : 0 < H₂ - H₁ := sub_pos.mpr hH
  let φ : ℝ → ℝ := fun u ↦ H₁ + (H₂ - H₁) * u
  have hmeas : Measurable φ := by fun_prop
  have hcont_g : Continuous (fun h : ℝ ↦ gaussianPDFReal 0 ((t ^ (2 * h)).toNNReal) x) := by
    have hpow : Continuous (fun h : ℝ ↦ t ^ (2 * h)) :=
      continuous_const.rpow (continuous_const.mul continuous_id) fun _ ↦ Or.inl ht.ne'
    have h_eq : (fun h : ℝ ↦ gaussianPDFReal 0 ((t ^ (2 * h)).toNNReal) x) =
        fun h : ℝ ↦
          Real.exp (-x ^ 2 / (2 * t ^ (2 * h))) / Real.sqrt (2 * Real.pi * t ^ (2 * h)) := by
      ext h
      simp only [gaussianPDFReal_def, sub_zero, Real.coe_toNNReal _ (Real.rpow_pos_of_pos ht _).le]
      ring
    rw [h_eq]
    exact (Continuous.rexp (continuous_const.div (hpow.const_mul 2) fun h ↦
      mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos ht _).ne')).div
      ((hpow.const_mul (2 * Real.pi)).sqrt) fun h ↦
      (Real.sqrt_pos.mpr (mul_pos (by positivity) (Real.rpow_pos_of_pos ht _))).ne'
  rw [fbmrePDF_apply, betaIntervalHurstMeasure_apply, fourParamBetaMeasure_def,
    integral_map hmeas.aemeasurable hcont_g.aestronglyMeasurable,
    TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul hα hβ,
    smul_eq_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hcomp := intervalIntegral.integral_comp_mul_add
    (f := fun h : ℝ ↦
      (h - H₁) ^ (α - 1) * (H₂ - h) ^ (β - 1) * Real.exp (-x ^ 2 / (2 * t ^ (2 * h))) /
        Real.sqrt (2 * Real.pi * t ^ (2 * h)))
    (a := (0 : ℝ)) (b := (1 : ℝ)) (c := H₂ - H₁) (d := H₁) hba.ne'
  have h0 : (H₂ - H₁) * (0 : ℝ) + H₁ = H₁ := by ring
  have h1 : (H₂ - H₁) * (1 : ℝ) + H₁ = H₂ := by ring
  rw [h0, h1, smul_eq_mul] at hcomp
  have hcongr : ∀ᵐ u ∂volume, u ∈ Set.uIoc (0 : ℝ) 1 →
      (u ^ (α - 1) * (1 - u) ^ (β - 1)) • gaussianPDFReal 0 ((t ^ (2 * φ u)).toNNReal) x =
      ((H₂ - H₁) ^ (α - 1) * (H₂ - H₁) ^ (β - 1))⁻¹ *
        ((φ u - H₁) ^ (α - 1) * (H₂ - φ u) ^ (β - 1) *
          Real.exp (-x ^ 2 / (2 * t ^ (2 * φ u))) /
          Real.sqrt (2 * Real.pi * t ^ (2 * φ u))) := by
    rw [Set.uIoc_of_le zero_le_one]
    filter_upwards with u hu
    have hu0 : 0 < u := hu.1
    have hu1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
    have hφ1 : φ u - H₁ = (H₂ - H₁) * u := by dsimp [φ]; ring
    have hφ2 : H₂ - φ u = (H₂ - H₁) * (1 - u) := by dsimp [φ]; ring
    rw [hφ1, hφ2, Real.mul_rpow hba.le hu0.le, Real.mul_rpow hba.le hu1]
    have ha_ne : (H₂ - H₁) ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hba _).ne'
    have hb_ne : (H₂ - H₁) ^ (β - 1) ≠ 0 := (Real.rpow_pos_of_pos hba _).ne'
    simp only [smul_eq_mul, gaussianPDFReal_def, sub_zero,
      Real.coe_toNNReal _ (Real.rpow_pos_of_pos ht _).le]
    field_simp [ha_ne, hb_ne]
  rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const_mul]
  have hint_eq : ∫ u in (0 : ℝ)..1,
      (φ u - H₁) ^ (α - 1) * (H₂ - φ u) ^ (β - 1) *
        Real.exp (-x ^ 2 / (2 * t ^ (2 * φ u))) /
        Real.sqrt (2 * Real.pi * t ^ (2 * φ u)) =
      (H₂ - H₁)⁻¹ * ∫ h in H₁..H₂,
        (h - H₁) ^ (α - 1) * (H₂ - h) ^ (β - 1) * Real.exp (-x ^ 2 / (2 * t ^ (2 * h))) /
          Real.sqrt (2 * Real.pi * t ^ (2 * h)) := by
    have hfun : (fun u : ℝ ↦
        (φ u - H₁) ^ (α - 1) * (H₂ - φ u) ^ (β - 1) *
          Real.exp (-x ^ 2 / (2 * t ^ (2 * φ u))) /
          Real.sqrt (2 * Real.pi * t ^ (2 * φ u))) =
        fun u : ℝ ↦
          ((H₂ - H₁) * u + H₁ - H₁) ^ (α - 1) * (H₂ - ((H₂ - H₁) * u + H₁)) ^ (β - 1) *
            Real.exp (-x ^ 2 / (2 * t ^ (2 * ((H₂ - H₁) * u + H₁)))) /
            Real.sqrt (2 * Real.pi * t ^ (2 * ((H₂ - H₁) * u + H₁))) := by
      ext u; dsimp [φ]; ring_nf
    rw [hfun, hcomp]
  rw [hint_eq]
  have hpow_sum : (H₂ - H₁) ^ (α - 1) * (H₂ - H₁) ^ (β - 1) * (H₂ - H₁) =
      (H₂ - H₁) ^ (α + β - 1) := by
    rw [← Real.rpow_add hba, ← Real.rpow_add_one hba.ne']
    congr 1; ring
  have ha_ne : (H₂ - H₁) ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hba _).ne'
  have hb1_ne : (H₂ - H₁) ^ (β - 1) ≠ 0 := (Real.rpow_pos_of_pos hba _).ne'
  have hb_ne : beta α β ≠ 0 := (beta_pos hα hβ).ne'
  have hpow_ne : (H₂ - H₁) ^ (α + β - 1) ≠ 0 := (Real.rpow_pos_of_pos hba _).ne'
  have hscalar :
      (1 / beta α β) * (((H₂ - H₁) ^ (α - 1) * (H₂ - H₁) ^ (β - 1))⁻¹ * (H₂ - H₁)⁻¹) =
        1 / ((H₂ - H₁) ^ (α + β - 1) * beta α β) := by
    field_simp [hb_ne, hpow_ne, ha_ne, hb1_ne, hba.ne']
    rw [← hpow_sum]
    ring
  rw [← mul_assoc ((H₂ - H₁) ^ (α - 1) * (H₂ - H₁) ^ (β - 1))⁻¹,
    ← mul_assoc (1 / beta α β), hscalar, mul_comm]

/-- **Mean squared displacement of FBMRE with scaled Beta distribution on `[H₁, H₂]`
(`\label{for40}`, l. 410)**: `𝔼[B_ℋ(t)^2] = t^{2 H₁} {}_1 F_1(α, α + β, 2 (H₂ - H₁) log t)`
for `t > 0`. -/
theorem betaIntervalHurstMeasure_fbmreMSD {H₁ H₂ α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {t : ℝ} (ht : 0 < t) :
    fbmreMSD (betaIntervalHurstMeasure H₁ H₂ α β) t =
      t ^ (2 * H₁) * Real.kummerM α (α + β) (2 * (H₂ - H₁) * Real.log t) := by
  rw [fbmreMSD_apply, betaIntervalHurstMeasure_mgf hα hβ (2 * Real.log t)]
  have hexp : Real.exp (2 * Real.log t * H₁) = t ^ (2 * H₁) := by
    rw [show 2 * Real.log t * H₁ = Real.log t * (2 * H₁) by ring,
      ← Real.rpow_def_of_pos ht]
  rw [hexp, show 2 * Real.log t * (H₂ - H₁) = 2 * (H₂ - H₁) * Real.log t by ring]

/-- **Short-time (`t → 0+`) MSD asymptotic for scaled Beta distribution on `[H₁, H₂]`
(`\label{beta_small}`, l. 417)**:
`𝔼[B_ℋ(t)^2] ~ Γ(α + β) t^{2 H₁} / (Γ(β) (2 (H₂ - H₁) log(1 / t))^α)` as `t → 0+`
(with `Γ(β)` in the denominator; see `## Formalization Notes` in
`Papers/arxiv_2206_03818/README.md`). -/
theorem betaIntervalHurstMeasure_fbmreMSD_tendsto_nhdsGT_zero {H₁ H₂ α β : ℝ}
    (hH : H₁ < H₂) (hα : 0 < α) (hβ : 0 < β) :
    Tendsto
      (fun t : ℝ ↦ fbmreMSD (betaIntervalHurstMeasure H₁ H₂ α β) t /
        (Real.Gamma (α + β) * t ^ (2 * H₁) /
          (Real.Gamma β * (2 * (H₂ - H₁) * Real.log (1 / t)) ^ α)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hba : 0 < H₂ - H₁ := sub_pos.mpr hH
  have hb : 0 < α + β := add_pos hα hβ
  have hG_pos : 0 < Real.Gamma (α + β) / Real.Gamma β :=
    div_pos (Real.Gamma_pos_of_pos hb) (Real.Gamma_pos_of_pos hβ)
  have h_arg : Tendsto (fun t : ℝ ↦ (H₂ - H₁) * (2 * Real.log (1 / t)))
      (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    tendsto_two_mul_log_inv_nhdsGT_zero.const_mul_atTop hba
  have h_kum := (Real.tendsto_rpow_mul_kummerM_neg hα (by linarith : α < α + β)).comp h_arg
  have hsub : α + β - α = β := by ring
  rw [hsub] at h_kum
  have h_div := h_kum.div_const (Real.Gamma (α + β) / Real.Gamma β)
  rw [div_self hG_pos.ne'] at h_div
  refine h_div.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
  dsimp only [Function.comp_def]
  rw [betaIntervalHurstMeasure_fbmreMSD hα hβ ht0, one_div, Real.log_inv,
    show -((H₂ - H₁) * (2 * -Real.log t)) = 2 * (H₂ - H₁) * Real.log t by ring,
    show (H₂ - H₁) * (2 * -Real.log t) = 2 * (H₂ - H₁) * -Real.log t by ring]
  field_simp [hG_pos.ne', (Real.rpow_pos_of_pos ht0 (2 * H₁)).ne']

/-- **Long-time (`t → ∞`) MSD asymptotic for scaled Beta distribution on `[H₁, H₂]`
(`\label{beta_large}`, l. 423)**:
`𝔼[B_ℋ(t)^2] ~ Γ(α + β) t^{2 H₂} / (Γ(α) (2 (H₂ - H₁) log t)^β)` as `t → ∞`. -/
theorem betaIntervalHurstMeasure_fbmreMSD_tendsto_atTop {H₁ H₂ α β : ℝ}
    (hH : H₁ < H₂) (hα : 0 < α) (hβ : 0 < β) :
    Tendsto
      (fun t : ℝ ↦ fbmreMSD (betaIntervalHurstMeasure H₁ H₂ α β) t /
        (Real.Gamma (α + β) * t ^ (2 * H₂) /
          (Real.Gamma α * (2 * (H₂ - H₁) * Real.log t) ^ β)))
      atTop (nhds 1) := by
  have hba : 0 < H₂ - H₁ := sub_pos.mpr hH
  have hb : 0 < α + β := add_pos hα hβ
  have hG_pos : 0 < Real.Gamma (α + β) / Real.Gamma α :=
    div_pos (Real.Gamma_pos_of_pos hb) (Real.Gamma_pos_of_pos hα)
  have h_arg : Tendsto (fun t : ℝ ↦ 2 * (H₂ - H₁) * Real.log t) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop (mul_pos two_pos hba)
  have h_kum := (Real.tendsto_rpow_mul_kummerM_neg hβ (by linarith : β < α + β)).comp h_arg
  have hsub : α + β - β = α := by ring
  rw [hsub] at h_kum
  have h_div := h_kum.div_const (Real.Gamma (α + β) / Real.Gamma α)
  rw [div_self hG_pos.ne'] at h_div
  refine h_div.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht0
  dsimp only [Function.comp_def]
  rw [betaIntervalHurstMeasure_fbmreMSD hα hβ ht0,
    Real.kummerM_kummer_transform α (add_natCast_ne_zero_of_pos hb) (2 * (H₂ - H₁) * Real.log t),
    show α + β - α = β by ring]
  have hpow : t ^ (2 * H₁) * Real.exp (2 * (H₂ - H₁) * Real.log t) = t ^ (2 * H₂) := by
    rw [Real.rpow_def_of_pos ht0, Real.rpow_def_of_pos ht0, ← Real.exp_add]
    congr 1; ring
  rw [← mul_assoc, hpow]
  field_simp [hG_pos.ne', (Real.rpow_pos_of_pos ht0 (2 * H₂)).ne']

/-- **Increment autocovariance function for scaled Beta distribution on `[H₁, H₂]`
(`\label{acvf_beta_h1h2}`, ll. 432–435)**. -/
theorem betaIntervalHurstMeasure_fbmreACVF {H₁ H₂ α β τ Δ : ℝ}
    (hH₁ : 0 ≤ H₁) (hH : H₁ < H₂) (hH₂ : H₂ ≤ 1) (hα : 0 < α) (hβ : 0 < β)
    (hτ : 0 < τ) (hΔ : 0 < Δ) (hne : τ ≠ Δ) :
    fbmreACVF (betaIntervalHurstMeasure H₁ H₂ α β) τ Δ =
      (1 / 2 : ℝ) *
        ((τ + Δ) ^ (2 * H₁) *
            Real.kummerM α (α + β) (2 * (H₂ - H₁) * Real.log (τ + Δ)) +
          |τ - Δ| ^ (2 * H₁) *
            Real.kummerM α (α + β) (2 * (H₂ - H₁) * Real.log |τ - Δ|) -
          2 * τ ^ (2 * H₁) *
            Real.kummerM α (α + β) (2 * (H₂ - H₁) * Real.log τ)) := by
  have : IsProbabilityMeasure (betaIntervalHurstMeasure H₁ H₂ α β) :=
    isProbabilityMeasure_betaIntervalHurstMeasure hα hβ H₁ H₂
  have hτΔ : 0 < τ + Δ := by linarith
  have habs : 0 < |τ - Δ| := abs_pos.mpr (sub_ne_zero.mpr hne)
  rw [fbmreACVF_eq_mgf
      (betaIntervalHurstMeasure_compl_Ioo_zero_one_eq_zero hH₁ hH hH₂ α β) hτ hΔ hne,
    ← fbmreMSD_apply, ← fbmreMSD_apply, ← fbmreMSD_apply,
    betaIntervalHurstMeasure_fbmreMSD hα hβ hτΔ,
    betaIntervalHurstMeasure_fbmreMSD hα hβ habs,
    betaIntervalHurstMeasure_fbmreMSD hα hβ hτ]
  ring

/-- Zero-lag increment variance `C_ℋ(0, Δ) = Δ^{2 H₁} {}_1 F_1(α, α + β, 2 (H₂ - H₁) log Δ)`
for the scaled Beta Hurst distribution on `[H₁, H₂]`. -/
theorem betaIntervalHurstMeasure_fbmreACVF_zero {H₁ H₂ α β Δ : ℝ}
    (hH₁ : 0 ≤ H₁) (hH : H₁ < H₂) (hH₂ : H₂ ≤ 1) (hα : 0 < α) (hβ : 0 < β) (hΔ : 0 < Δ) :
    fbmreACVF (betaIntervalHurstMeasure H₁ H₂ α β) 0 Δ =
      Δ ^ (2 * H₁) * Real.kummerM α (α + β) (2 * (H₂ - H₁) * Real.log Δ) := by
  have h_supp := betaIntervalHurstMeasure_compl_Ioo_zero_one_eq_zero hH₁ hH hH₂ α β
  have hae : ∀ᵐ h ∂betaIntervalHurstMeasure H₁ H₂ α β, h ∈ Set.Ioo (0 : ℝ) 1 := by
    rwa [ae_iff]
  rw [fbmreACVF_apply, ← betaIntervalHurstMeasure_fbmreMSD hα hβ hΔ, fbmreMSD_apply, mgf]
  refine integral_congr_ae ?_
  filter_upwards [hae] with h hh
  simp only [fgnACVF_apply, id_eq, zero_add, zero_sub, abs_neg, abs_of_pos hΔ,
    Real.zero_rpow (by linarith [hh.1] : 2 * h ≠ 0), mul_zero, sub_zero]
  rw [← two_mul, ← mul_assoc, one_div_mul_cancel two_ne_zero, one_mul, Real.rpow_def_of_pos hΔ]
  congr 1; ring

end BetaScaledInterval

end Papers.arxiv_2206_03818

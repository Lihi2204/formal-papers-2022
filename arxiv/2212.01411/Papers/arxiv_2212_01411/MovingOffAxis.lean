module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Asher Roberts, "The Multivariate Rate of Convergence for Selberg's Central Limit Theorem",
arXiv:2212.01411 (Ann. Appl. Probab., 2024), https://arxiv.org/abs/2212.01411
(DOI: https://doi.org/10.1214/23-aap2042). Original paper copyright (c) 2024 Asher Roberts,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2212_01411.Defs
public import Papers.arxiv_2212_01411.OffAxis

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Moving Off the Critical Axis (Proposition 1)

This module proves Proposition 1 of Asher Roberts
(`arXiv:2212.01411`), bounding the Dudley distance between the critical-line observable `vecV`
and the off-axis observable `vecW` at abscissa `σ₀ = 1/2 + K (log log log T)² / log T`.

## Main declarations

- `SelbergCLT.dudleyDistRV_vecV_vecW_isBigO`:
  `d_D(vecV, vecW) =O[atTop] (log log log T)² / √(log log T)` for `K > 0` and shifts satisfying
  eventually `|h T| ≤ T / 2` and `|h' T| ≤ T / 2`.

## Source correspondence

- Proposition : `SelbergCLT.dudleyDistRV_vecV_vecW_isBigO`.

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped Real

namespace Papers.arxiv_2212_01411

namespace SelbergCLT

open Papers.arxiv_2212_01411.ProbabilityTheory
open Papers.arxiv_2212_01411.RiemannZeta

noncomputable section

private lemma intervalIntegrable_abs_log_norm_riemannZeta_sub {T σ h : ℝ} (hT : 4 ≤ T)
    (hσ : (1 / 2 : ℝ) ≤ σ) (hh : |h| ≤ T / 2) :
    IntervalIntegrable (fun t : ℝ ↦
      |Real.log ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * ((t : ℂ) + (h : ℂ)))‖ -
       Real.log ‖riemannZeta ((σ : ℂ) + Complex.I * ((t : ℂ) + (h : ℂ)))‖|)
      volume T (2 * T) := by
  have hh_lo : -(T / 2) ≤ h := (abs_le.1 hh).1
  have ha : 2 ≤ T + h := by linarith
  have hab : T + h ≤ 2 * T + h := by linarith
  have h1 : IntervalIntegrable
      (fun u : ℝ ↦ Real.log ‖riemannZeta ((1 / 2 : ℂ) + (u : ℂ) * Complex.I)‖)
      volume (T + h) (2 * T + h) := by
    simpa using intervalIntegrable_log_norm_riemannZeta ha hab (σ := 1 / 2) le_rfl
  have h2 : IntervalIntegrable
      (fun u : ℝ ↦ Real.log ‖riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I)‖)
      volume (T + h) (2 * T + h) :=
    intervalIntegrable_log_norm_riemannZeta ha hab hσ
  have hsub := ((h1.sub h2).abs).comp_add_right h
  rw [add_sub_cancel_right, add_sub_cancel_right] at hsub
  refine hsub.congr fun t _ ↦ ?_
  have hc1 : (1 / 2 : ℂ) + ((t + h : ℝ) : ℂ) * Complex.I =
      (1 / 2 : ℂ) + Complex.I * ((t : ℂ) + (h : ℂ)) := by push_cast; ring
  have hc2 : (σ : ℂ) + ((t + h : ℝ) : ℂ) * Complex.I =
      (σ : ℂ) + Complex.I * ((t : ℂ) + (h : ℂ)) := by push_cast; ring
  simp only [hc1, hc2]

private lemma integral_uniformMeasure_abs_log_norm_sub_div_le {C T σ h s : ℝ}
    (hT : 4 ≤ T) (hσ : (1 / 2 : ℝ) < σ) (hh : |h| ≤ T / 2) (hs : 0 < s)
    (hshift : (1 / T) * ∫ t in T..(2 * T),
      |Real.log ‖riemannZeta ((1 / 2 : ℂ) + ((t + h : ℝ) : ℂ) * Complex.I)‖ -
       Real.log ‖riemannZeta ((σ : ℂ) + ((t + h : ℝ) : ℂ) * Complex.I)‖| ≤
      C * (σ - 1 / 2) * Real.log T) :
    Integrable (fun t : ℝ ↦
      |Real.log ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * ((t : ℂ) + (h : ℂ)))‖ / s -
       Real.log ‖riemannZeta ((σ : ℂ) + Complex.I * ((t : ℂ) + (h : ℂ)))‖ / s|)
      (TauCeti.Probability.uniformMeasure T (2 * T)) ∧
    ∫ t, |Real.log ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * ((t : ℂ) + (h : ℂ)))‖ / s -
          Real.log ‖riemannZeta ((σ : ℂ) + Complex.I * ((t : ℂ) + (h : ℂ)))‖ / s|
      ∂(TauCeti.Probability.uniformMeasure T (2 * T)) ≤
      (C * (σ - 1 / 2) * Real.log T) / s := by
  have heq_fun : (fun t : ℝ ↦
      |Real.log ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * ((t : ℂ) + (h : ℂ)))‖ / s -
       Real.log ‖riemannZeta ((σ : ℂ) + Complex.I * ((t : ℂ) + (h : ℂ)))‖ / s|) =
      fun t : ℝ ↦ s⁻¹ *
        |Real.log ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * ((t : ℂ) + (h : ℂ)))‖ -
         Real.log ‖riemannZeta ((σ : ℂ) + Complex.I * ((t : ℂ) + (h : ℂ)))‖| := by
    funext t
    rw [← sub_div, abs_div, abs_of_pos hs, div_eq_inv_mul]
  have hint_ivl := (intervalIntegrable_abs_log_norm_riemannZeta_sub hT hσ.le hh).const_mul s⁻¹
  have hint_unif : Integrable (fun t : ℝ ↦
      |Real.log ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * ((t : ℂ) + (h : ℂ)))‖ / s -
       Real.log ‖riemannZeta ((σ : ℂ) + Complex.I * ((t : ℂ) + (h : ℂ)))‖ / s|)
      (TauCeti.Probability.uniformMeasure T (2 * T)) := by
    rw [heq_fun]
    exact TauCeti.Probability.integrable_uniformMeasure
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).1 hint_ivl)
  refine ⟨hint_unif, ?_⟩
  rw [heq_fun, TauCeti.Probability.integral_uniformMeasure (by linarith : T ≤ 2 * T),
    smul_eq_mul, intervalIntegral.integral_const_mul]
  have hcongr : (∫ t in T..(2 * T),
      |Real.log ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * ((t : ℂ) + (h : ℂ)))‖ -
       Real.log ‖riemannZeta ((σ : ℂ) + Complex.I * ((t : ℂ) + (h : ℂ)))‖|) =
      ∫ t in T..(2 * T),
        |Real.log ‖riemannZeta ((1 / 2 : ℂ) + ((t + h : ℝ) : ℂ) * Complex.I)‖ -
         Real.log ‖riemannZeta ((σ : ℂ) + ((t + h : ℝ) : ℂ) * Complex.I)‖| := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hc1 : (1 / 2 : ℂ) + Complex.I * ((t : ℂ) + (h : ℂ)) =
        (1 / 2 : ℂ) + ((t + h : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hc2 : (σ : ℂ) + Complex.I * ((t : ℂ) + (h : ℂ)) =
        (σ : ℂ) + ((t + h : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hc1, hc2]
  rw [hcongr, show (2 * T - T)⁻¹ = 1 / T by rw [one_div]; congr 1; ring]
  calc (1 / T) * (s⁻¹ * ∫ t in T..(2 * T),
        |Real.log ‖riemannZeta ((1 / 2 : ℂ) + ((t + h : ℝ) : ℂ) * Complex.I)‖ -
         Real.log ‖riemannZeta ((σ : ℂ) + ((t + h : ℝ) : ℂ) * Complex.I)‖|)
      = ((1 / T) * ∫ t in T..(2 * T),
          |Real.log ‖riemannZeta ((1 / 2 : ℂ) + ((t + h : ℝ) : ℂ) * Complex.I)‖ -
           Real.log ‖riemannZeta ((σ : ℂ) + ((t + h : ℝ) : ℂ) * Complex.I)‖|) / s := by
          rw [div_eq_inv_mul]; ring
    _ ≤ (C * (σ - 1 / 2) * Real.log T) / s :=
        div_le_div_of_nonneg_right hshift hs.le

/-- **Proposition 1:** Moving from the critical line `Re s = 1 / 2`
to `Re s = σ₀ = 1 / 2 + K (log log log T)² / log T` incurs a Dudley-distance error of order
`O((log log log T)² / √(log log T))` whenever `K > 0` and the shifts satisfy eventually
`|h T| ≤ T / 2` and `|h' T| ≤ T / 2`. -/
theorem dudleyDistRV_vecV_vecW_isBigO {K : ℝ} (hK : 0 < K)
    {h h' : ℝ → ℝ} (hh : ∀ᶠ T in atTop, |h T| ≤ T / 2)
    (hh' : ∀ᶠ T in atTop, |h' T| ≤ T / 2) :
    (fun T ↦ dudleyDistRV (TauCeti.Probability.uniformMeasure T (2 * T))
      (vecV T (h T) (h' T)) (vecW K T (h T) (h' T))) =O[atTop]
    (fun T ↦ (Real.log (Real.log (Real.log T))) ^ 2 / Real.sqrt (Real.log (Real.log T))) := by
  obtain ⟨C, hC, T₀, hT₀, hshift⟩ := exists_offAxis_log_norm_riemannZeta_shift_bound
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * Real.sqrt 2 * C * K, ?_⟩
  have hll : Tendsto (fun T : ℝ ↦ Real.log (Real.log T)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop (max T₀ 4), eventually_sigmaZero_mem hK,
    eventually_stdDev_pos, hll.eventually_gt_atTop 0, hh, hh'] with
    T hT ⟨hσlo, _⟩ hs hllpos hhT hh'T
  have hT_T₀ : T₀ ≤ T := (le_max_left T₀ 4).trans hT
  have hT4 : 4 ≤ T := (le_max_right T₀ 4).trans hT
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure T (2 * T)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  have hb0 := integral_uniformMeasure_abs_log_norm_sub_div_le hT4 hσlo hhT hs
    (hshift T hT_T₀ (sigmaZero K T) hσlo (h T) hhT)
  have hb1 := integral_uniformMeasure_abs_log_norm_sub_div_le hT4 hσlo hh'T hs
    (hshift T hT_T₀ (sigmaZero K T) hσlo (h' T) hh'T)
  have hdud := dudleyDistRV_fin2_le_integral_l1
    (TauCeti.Probability.uniformMeasure T (2 * T))
    (measurable_vecV T (h T) (h' T)).aemeasurable
    (measurable_vecW K T (h T) (h' T)).aemeasurable
    (by simpa [vecV_def, vecW_def] using hb0.1)
    (by simpa [vecV_def, vecW_def] using hb1.1)
  have hdud_le : dudleyDistRV (TauCeti.Probability.uniformMeasure T (2 * T))
      (vecV T (h T) (h' T)) (vecW K T (h T) (h' T)) ≤
      2 * ((C * (sigmaZero K T - 1 / 2) * Real.log T) / stdDev T) := by
    have h0 : ∫ t, |vecV T (h T) (h' T) t 0 - vecW K T (h T) (h' T) t 0|
        ∂(TauCeti.Probability.uniformMeasure T (2 * T)) ≤
        (C * (sigmaZero K T - 1 / 2) * Real.log T) / stdDev T := by
      simpa [vecV_def, vecW_def] using hb0.2
    have h1 : ∫ t, |vecV T (h T) (h' T) t 1 - vecW K T (h T) (h' T) t 1|
        ∂(TauCeti.Probability.uniformMeasure T (2 * T)) ≤
        (C * (sigmaZero K T - 1 / 2) * Real.log T) / stdDev T := by
      simpa [vecV_def, vecW_def] using hb1.2
    linarith
  have hsimp : 2 * ((C * (sigmaZero K T - 1 / 2) * Real.log T) / stdDev T) =
      (2 * Real.sqrt 2 * C * K) *
        ((Real.log (Real.log (Real.log T))) ^ 2 / Real.sqrt (Real.log (Real.log T))) := by
    have hσ_sub : (sigmaZero K T - 1 / 2) * Real.log T =
        K * (Real.log (Real.log (Real.log T))) ^ 2 := by
      rw [sigmaZero_def, paramW_def, add_sub_cancel_left, div_mul_cancel₀ _ hlogT_pos.ne']
    have hsd : stdDev T = Real.sqrt (Real.log (Real.log T)) / Real.sqrt 2 := by
      rw [stdDev_def, one_div_mul_eq_div, Real.sqrt_div hllpos.le]
    rw [mul_assoc C, hσ_sub, hsd]
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
    have hsqll : Real.sqrt (Real.log (Real.log T)) ≠ 0 := (Real.sqrt_pos.2 hllpos).ne'
    field_simp [hsq2, hsqll]
  have hrhs_nn : 0 ≤ (Real.log (Real.log (Real.log T))) ^ 2 /
      Real.sqrt (Real.log (Real.log T)) := by positivity
  rw [Real.norm_of_nonneg (dudleyDistRV_nonneg _ _ _), Real.norm_of_nonneg hrhs_nn]
  linarith

end

end SelbergCLT

end Papers.arxiv_2212_01411

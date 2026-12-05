module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Abhishek Das, "Explicit structure of the vanishing viscosity limits with initial data consisting
of delta-distributions starting from two point sources", arXiv:2209.07142 (v1),
https://arxiv.org/abs/2209.07142. Original paper copyright (c) 2022 Abhishek Das, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics

/-!
# Unnormalized Complementary Error Function and Asymptotic Factor

This module formalizes the unnormalized complementary error function
`paperErfc z = ∫ t in Set.Ioi z, Real.exp (-t ^ 2)` used throughout Abhishek Das's paper
`arXiv:2209.07142v1`, together with its bridge to `TauCeti.Real.erfc`, reflection and calculus
identities, `C^n` smoothness for all `n : ℕ∞`, quantitative and little-`o` asymptotic expansions,
and the scaled asymptotic factor `erfcFactor z = z * paperErfc z * Real.exp (z ^ 2)`.

## Main declarations

- `Papers.arxiv_2209_07142.paperErfc`, `Papers.arxiv_2209_07142.paperErfc_def`,
  `Papers.arxiv_2209_07142.paperErfc_eq_sqrt_pi_div_two_mul_erfc`,
  `Papers.arxiv_2209_07142.paperErfc_pos`, `Papers.arxiv_2209_07142.paperErfc_lt_sqrt_pi`,
  `Papers.arxiv_2209_07142.paperErfc_zero`,
  `Papers.arxiv_2209_07142.paperErfc_add_paperErfc_neg`,
  `Papers.arxiv_2209_07142.paperErfc_neg`, `Papers.arxiv_2209_07142.hasDerivAt_paperErfc`,
  `Papers.arxiv_2209_07142.deriv_paperErfc`,
  `Papers.arxiv_2209_07142.continuous_paperErfc`,
  `Papers.arxiv_2209_07142.contDiff_paperErfc`,
  `Papers.arxiv_2209_07142.strictAnti_paperErfc`,
  `Papers.arxiv_2209_07142.tendsto_paperErfc_atTop`,
  `Papers.arxiv_2209_07142.tendsto_paperErfc_atBot`: definition, reflection identity,
  derivatives, `C^n` smoothness, strict antitonicity, bounds, and limits at `±∞`.
- `Papers.arxiv_2209_07142.paperErfc_asymp_bound`,
  `Papers.arxiv_2209_07142.paperErfc_isLittleO_expansion`,
  `Papers.arxiv_2209_07142.erfcFactor`, `Papers.arxiv_2209_07142.erfcFactor_def`,
  `Papers.arxiv_2209_07142.erfcFactor_zero`, `Papers.arxiv_2209_07142.erfcFactor_pos`,
  `Papers.arxiv_2209_07142.tendsto_sq_mul_abs_erfcFactor_sub_half`,
  `Papers.arxiv_2209_07142.tendsto_erfcFactor_atTop`: quantitative and little-`o` asymptotic
  expansions and limit properties of `f(z) = z * paperErfc z * exp (z ^ 2)`.

## Source correspondence

From `Interaction_between_two_delta_waves.tex`:

- Section 2 (`paperErfc` definition and properties 1–3, lines 906–960): `paperErfc`,
  `contDiff_paperErfc`, `tendsto_paperErfc_atTop`, `paperErfc_isLittleO_expansion`, `erfcFactor`,
  `tendsto_erfcFactor_atTop`.
- Appendix, Item 1(a)–(d) (lines 2861–2918): `paperErfc_add_paperErfc_neg`,
  `tendsto_paperErfc_atTop`, `paperErfc_asymp_bound`, `paperErfc_isLittleO_expansion`,
  `tendsto_sq_mul_abs_erfcFactor_sub_half`, `tendsto_erfcFactor_atTop`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2209_07142

/-! ### Unnormalized complementary error function and basic properties -/

/-- Unnormalized complementary error function `∫ t in Set.Ioi z, exp (-t ^ 2)`. -/
def paperErfc (z : ℝ) : ℝ := ∫ t in Set.Ioi z, Real.exp (-t ^ 2)

/-- Defining improper-integral formula for `paperErfc`. -/
theorem paperErfc_def (z : ℝ) : paperErfc z = ∫ t in Set.Ioi z, Real.exp (-t ^ 2) := rfl

/-- Bridge linking `paperErfc` to `TauCeti.Real.erfc`:
`paperErfc z = (√π / 2) * TauCeti.Real.erfc z`. -/
theorem paperErfc_eq_sqrt_pi_div_two_mul_erfc (z : ℝ) :
    paperErfc z = Real.sqrt Real.pi / 2 * TauCeti.Real.erfc z :=
  TauCeti.Real.integral_Ioi_exp_neg_sq z

/-- Strict positivity of `paperErfc` on `ℝ`. -/
theorem paperErfc_pos (z : ℝ) : 0 < paperErfc z := by
  rw [paperErfc_eq_sqrt_pi_div_two_mul_erfc]
  exact mul_pos (by positivity) (TauCeti.Real.erfc_pos z)

/-- Strict upper bound `paperErfc z < √π` on `ℝ`. -/
theorem paperErfc_lt_sqrt_pi (z : ℝ) : paperErfc z < Real.sqrt Real.pi := by
  rw [paperErfc_eq_sqrt_pi_div_two_mul_erfc]
  have h := mul_lt_mul_of_pos_left (TauCeti.Real.erfc_lt_two z)
    (by positivity : 0 < Real.sqrt Real.pi / 2)
  linarith

/-- Evaluation of `paperErfc` at `0`: `paperErfc 0 = √π / 2`. -/
@[simp, grind =]
theorem paperErfc_zero : paperErfc 0 = Real.sqrt Real.pi / 2 := by
  rw [paperErfc_eq_sqrt_pi_div_two_mul_erfc, TauCeti.Real.erfc_zero, mul_one]

/-- Reflection identity `paperErfc z + paperErfc (-z) = √π` for all `z : ℝ`. -/
theorem paperErfc_add_paperErfc_neg (z : ℝ) :
    paperErfc z + paperErfc (-z) = Real.sqrt Real.pi := by
  rw [paperErfc_eq_sqrt_pi_div_two_mul_erfc, paperErfc_eq_sqrt_pi_div_two_mul_erfc,
    TauCeti.Real.erfc_neg]
  ring

/-- Negation formula `paperErfc (-z) = √π - paperErfc z` for all `z : ℝ`. -/
@[simp, grind =]
theorem paperErfc_neg (z : ℝ) : paperErfc (-z) = Real.sqrt Real.pi - paperErfc z := by
  linarith [paperErfc_add_paperErfc_neg z]

/-- Derivative of `paperErfc` at every `z : ℝ`: `(paperErfc)'(z) = -exp (-z ^ 2)`. -/
theorem hasDerivAt_paperErfc (z : ℝ) : HasDerivAt paperErfc (-Real.exp (-z ^ 2)) z := by
  rw [show paperErfc = fun u ↦ Real.sqrt Real.pi / 2 * TauCeti.Real.erfc u from
    funext paperErfc_eq_sqrt_pi_div_two_mul_erfc]
  refine ((TauCeti.Real.hasDerivAt_erfc z).const_mul (Real.sqrt Real.pi / 2)).congr_deriv ?_
  have hπ : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hπ]

/-- Derivative of `paperErfc` in `deriv` form: `deriv paperErfc z = -exp (-z ^ 2)`. -/
@[simp, grind =]
theorem deriv_paperErfc (z : ℝ) : deriv paperErfc z = -Real.exp (-z ^ 2) :=
  (hasDerivAt_paperErfc z).deriv

/-- Continuity of `paperErfc` on `ℝ`. -/
@[fun_prop]
theorem continuous_paperErfc : Continuous paperErfc := by
  rw [show paperErfc = fun z ↦ Real.sqrt Real.pi / 2 * TauCeti.Real.erfc z from
    funext paperErfc_eq_sqrt_pi_div_two_mul_erfc]
  exact continuous_const.mul TauCeti.Real.continuous_erfc

/-- Smoothness (`C^n` for every `n : ℕ∞`) of `paperErfc` on `ℝ`. -/
@[fun_prop]
theorem contDiff_paperErfc {n : ℕ∞} : ContDiff ℝ n paperErfc := by
  have hinf : ContDiff ℝ ∞ paperErfc := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun z ↦ (hasDerivAt_paperErfc z).differentiableAt, ?_⟩
    rw [show deriv paperErfc = fun z : ℝ ↦ -Real.exp (-z ^ 2) from funext deriv_paperErfc]
    exact (Real.contDiff_exp.comp ((contDiff_id.pow 2).neg)).neg
  exact hinf.of_le (WithTop.coe_le_coe.mpr le_top)

/-- Strict antitonicity of `paperErfc` on `ℝ`. -/
theorem strictAnti_paperErfc : StrictAnti paperErfc := fun _ _ h ↦ by
  rw [paperErfc_eq_sqrt_pi_div_two_mul_erfc, paperErfc_eq_sqrt_pi_div_two_mul_erfc]
  exact mul_lt_mul_of_pos_left (TauCeti.Real.strictAnti_erfc h) (by positivity)

/-- Limit of `paperErfc z` as `z → +∞`: `paperErfc z → 0`. -/
theorem tendsto_paperErfc_atTop : Tendsto paperErfc atTop (𝓝 0) := by
  have h := TauCeti.Real.tendsto_erfc_atTop.const_mul (Real.sqrt Real.pi / 2)
  rw [mul_zero] at h
  exact h.congr fun z ↦ (paperErfc_eq_sqrt_pi_div_two_mul_erfc z).symm

/-- Limit of `paperErfc z` as `z → -∞`: `paperErfc z → √π`. -/
theorem tendsto_paperErfc_atBot : Tendsto paperErfc atBot (𝓝 (Real.sqrt Real.pi)) := by
  have h := TauCeti.Real.tendsto_erfc_atBot.const_mul (Real.sqrt Real.pi / 2)
  rw [div_mul_cancel₀ _ two_ne_zero] at h
  exact h.congr fun z ↦ (paperErfc_eq_sqrt_pi_div_two_mul_erfc z).symm

/-! ### Asymptotic expansion and the scaled factor `erfcFactor` -/

/-- Explicit quantitative asymptotic error bound for `paperErfc z` on `(0, ∞)`:
`|z ^ 3 * (exp (z ^ 2) * paperErfc z - (1 / (2 * z) - 1 / (4 * z ^ 3)))| ≤ 3 / (8 * z ^ 2)`. -/
theorem paperErfc_asymp_bound {z : ℝ} (hz : 0 < z) :
    |z ^ 3 * (Real.exp (z ^ 2) * paperErfc z - (1 / (2 * z) - 1 / (4 * z ^ 3)))| ≤
      3 / (8 * z ^ 2) := by
  have hπ : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2 := TauCeti.Real.abs_erfc_sub_erfcAsympSum_lt 2 hz
  have hc1 : TauCeti.Real.erfcAsympCoeff 1 = 1 / 2 := by
    rw [TauCeti.Real.erfcAsympCoeff_succ, TauCeti.Real.erfcAsympCoeff_zero]; norm_num
  have hc2 : TauCeti.Real.erfcAsympCoeff 2 = 3 / 4 := by
    rw [TauCeti.Real.erfcAsympCoeff_succ, hc1]; norm_num
  have hsum : TauCeti.Real.erfcAsympSum 2 z =
      Real.exp (-z ^ 2) / (Real.sqrt Real.pi * z) * (1 - 1 / (2 * z ^ 2)) := by
    simp only [TauCeti.Real.erfcAsympSum_def, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, TauCeti.Real.erfcAsympCoeff_zero, hc1]
    ring
  rw [hsum, hc2] at h2
  have hscale : 0 < z ^ 3 * Real.exp (z ^ 2) * (Real.sqrt Real.pi / 2) := by positivity
  have hmul := (mul_lt_mul_of_pos_left h2 hscale).le
  have hlhs : z ^ 3 * Real.exp (z ^ 2) * (Real.sqrt Real.pi / 2) *
      |TauCeti.Real.erfc z -
        Real.exp (-z ^ 2) / (Real.sqrt Real.pi * z) * (1 - 1 / (2 * z ^ 2))| =
      |z ^ 3 * (Real.exp (z ^ 2) * paperErfc z - (1 / (2 * z) - 1 / (4 * z ^ 3)))| := by
    rw [← abs_of_pos hscale, ← abs_mul, paperErfc_eq_sqrt_pi_div_two_mul_erfc]
    congr 1
    have hexp : Real.exp (-z ^ 2) = (Real.exp (z ^ 2))⁻¹ := Real.exp_neg (z ^ 2)
    rw [hexp]
    field_simp [hπ, hz.ne', (Real.exp_pos (z ^ 2)).ne']
    ring
  have hrhs : z ^ 3 * Real.exp (z ^ 2) * (Real.sqrt Real.pi / 2) *
      (Real.exp (-z ^ 2) / (Real.sqrt Real.pi * z) * (3 / 4 / z ^ (2 * 2))) =
      3 / (8 * z ^ 2) := by
    have hexp : Real.exp (-z ^ 2) = (Real.exp (z ^ 2))⁻¹ := Real.exp_neg (z ^ 2)
    rw [hexp]
    field_simp [hπ, hz.ne', (Real.exp_pos (z ^ 2)).ne']
    ring
  rwa [hlhs, hrhs] at hmul

/-- Two-term little-`o` asymptotic expansion of `exp (z ^ 2) * paperErfc z` as `z → +∞`:
`exp (z ^ 2) * paperErfc z - (1 / (2 * z) - 1 / (4 * z ^ 3)) = o(1 / z ^ 3)`. -/
theorem paperErfc_isLittleO_expansion :
    (fun z : ℝ ↦ Real.exp (z ^ 2) * paperErfc z - (1 / (2 * z) - 1 / (4 * z ^ 3))) =o[atTop]
      (fun z : ℝ ↦ (1 : ℝ) / z ^ 3) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hlim : Tendsto (fun z : ℝ ↦ 3 / (8 * z ^ 2)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun z : ℝ ↦ 8 * z ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by norm_num : (0 : ℝ) < 8)
    exact tendsto_const_nhds.div_atTop hpow
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hlim.eventually (gt_mem_nhds hc)] with z hz hzc
  have hb := paperErfc_asymp_bound hz
  rw [abs_mul, abs_of_pos (pow_pos hz 3)] at hb
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  have h1 : |Real.exp (z ^ 2) * paperErfc z - (1 / (2 * z) - 1 / (4 * z ^ 3))| ≤
      (3 / (8 * z ^ 2)) * (1 / z ^ 3) := by
    rw [mul_one_div, le_div_iff₀ (pow_pos hz 3), mul_comm]
    exact hb
  exact h1.trans (mul_le_mul_of_nonneg_right hzc.le (by positivity))

/-- The scaled complementary error factor `f(z) = z * paperErfc z * exp (z ^ 2)`. -/
def erfcFactor (z : ℝ) : ℝ := z * paperErfc z * Real.exp (z ^ 2)

/-- Defining formula for `erfcFactor`. -/
theorem erfcFactor_def (z : ℝ) : erfcFactor z = z * paperErfc z * Real.exp (z ^ 2) := rfl

/-- Evaluation of `erfcFactor` at `0`: `erfcFactor 0 = 0`. -/
@[simp, grind =]
theorem erfcFactor_zero : erfcFactor 0 = 0 := by
  simp [erfcFactor_def]

/-- Positivity of `erfcFactor z` for `z > 0`. -/
theorem erfcFactor_pos {z : ℝ} (hz : 0 < z) : 0 < erfcFactor z := by
  rw [erfcFactor_def]
  exact mul_pos (mul_pos hz (paperErfc_pos z)) (Real.exp_pos _)

/-- Exact second-order rate `z ^ 2 * |erfcFactor z - 1 / 2| → 1 / 4` as `z → +∞`. -/
theorem tendsto_sq_mul_abs_erfcFactor_sub_half :
    Tendsto (fun z : ℝ ↦ z ^ 2 * |erfcFactor z - 1 / 2|) atTop (𝓝 (1 / 4)) := by
  have h38 : Tendsto (fun z : ℝ ↦ 3 / (8 * z ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by norm_num : (0 : ℝ) < 8))
  have hrem : Tendsto (fun z : ℝ ↦
      z ^ 3 * (Real.exp (z ^ 2) * paperErfc z - (1 / (2 * z) - 1 / (4 * z ^ 3))))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h38
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    rw [Real.norm_eq_abs]
    exact paperErfc_asymp_bound hz
  have hsub : Tendsto (fun z : ℝ ↦ z ^ 2 * (erfcFactor z - 1 / 2)) atTop (𝓝 (-(1 / 4))) := by
    have h := hrem.sub (tendsto_const_nhds (x := (1 / 4 : ℝ)))
    rw [zero_sub] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    rw [erfcFactor_def]
    field_simp [hz.ne']
    ring
  have habs := hsub.abs
  have hval : |-(1 / 4 : ℝ)| = 1 / 4 := by norm_num
  rw [hval] at habs
  refine habs.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  rw [abs_mul, abs_of_pos (pow_pos hz 2)]

/-- Limit `erfcFactor z → 1 / 2` as `z → +∞`. -/
theorem tendsto_erfcFactor_atTop : Tendsto erfcFactor atTop (𝓝 (1 / 2)) := by
  have hinv : Tendsto (fun z : ℝ ↦ (z ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have habs : Tendsto (fun z : ℝ ↦ |erfcFactor z - 1 / 2|) atTop (𝓝 0) := by
    have hmul := hinv.mul tendsto_sq_mul_abs_erfcFactor_sub_half
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    rw [← mul_assoc, inv_mul_cancel₀ (pow_pos hz 2).ne', one_mul]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.norm_eq_abs] using habs

end Papers.arxiv_2209_07142

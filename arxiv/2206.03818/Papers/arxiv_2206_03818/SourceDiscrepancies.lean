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


public import Papers.arxiv_2206_03818.Defs
public import Papers.arxiv_2206_03818.TwoPointAndUniform

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2206_03818.BetaDistribution
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Compiled-Source Discrepancy Definitions and Counterexamples

Formalization of compiled-source discrepancy witnesses (`Chaos_text.tex`, `arXiv:2206.03818v1`,
Notes 2–6 of `Papers/arxiv_2206_03818/README.md` (`## Formalization Notes`); Note 1 is proved in
`PrefactorAndFGN.lean`):
* Note 2 — Section 3.2 `\label{acvf_unif}` (ll. 364–366): missing factor `1 / 2` in the uniform
  ACVF.
* Note 3 — Appendix B `\label{app_unif}` (ll. 907–912): missing factor `1 / 2` in both short-lag
  and long-lag uniform ACVF asymptotics, plus the `log Δ` vs. `log(1 / τ)` short-lag discrepancy.
* Note 4 — Section 3.3 `\label{beta_small}` (l. 417): `Γ(α)` instead of `Γ(β)` in the short-time
  MSD asymptotic on `[H₁, H₂]`.
* Note 5 — Appendix D (l. 976): `Γ(β)` instead of `Γ(α)` in the large-step (`Δ ≫ τ ≫ 1`) ACVF
  asymptotic on `[H₁, H₂]`.
* Note 6 — Appendix D `\label{beta_app3}` (ll. 983–984): missing factor `2` in `(4 H₁ - 1)`
  (written `(2 H₁ - 1)`) and in `2 (H₂ - H₁)^2` (written `(H₂ - H₁)^2`), yielding both pointwise
  strict inequality and an asymptotic ratio `-3 ≠ 1` as `τ → ∞`.

## Main declarations

* `Papers.arxiv_2206_03818.paperUniformACVF`
* `Papers.arxiv_2206_03818.paperUniformACVF_eq_two_mul_fbmreACVF`
* `Papers.arxiv_2206_03818.erratum_acvf_unif_counterexample`
* `Papers.arxiv_2206_03818.erratum_appB_shortLag_counterexample`
* `Papers.arxiv_2206_03818.erratum_appB_longLag_counterexample`
* `Papers.arxiv_2206_03818.erratum_beta_small_msd_counterexample`
* `Papers.arxiv_2206_03818.erratum_beta_largeStep_acvf_counterexample`
* `Papers.arxiv_2206_03818.erratum_beta_app3_poly_identity`
* `Papers.arxiv_2206_03818.erratum_beta_app3_counterexample`
* `Papers.arxiv_2206_03818.erratum_beta_app3_asymp_counterexample`

## Source correspondence

Compiled source `Chaos_text.tex` (`arXiv:2206.03818v1`):
* Section 3.2 `\label{acvf_unif}` (ll. 364–366) & Appendix B `\label{app_unif}` (ll. 907–914).
* Section 3.3 `\label{beta_small}` (l. 417) & Appendix D (l. 976, `\label{beta_app3}` ll. 983–984).

## Formalization notes

The five compiled-source statement discrepancies in Sections 3.2–3.3 and Appendices B and D
(Notes 2–6 in `Papers/arxiv_2206_03818/README.md` `## Formalization Notes`, complementing Note 1
in `PrefactorAndFGN.lean`) are formalized here as explicit counterexample theorems alongside the
repaired asymptotics in `TwoPointAndUniform.lean`, `BetaDistribution.lean`,
`BetaACVFAsymptotics.lean`, and `NumericalBenchmarksAndErrata.lean`.
-/

public section

namespace Papers.arxiv_2206_03818

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology


/-! ### Private analysis helpers -/

private lemma integrable_rpow_of_ae_mem_Icc {μ : Measure ℝ} [IsFiniteMeasure μ]
    {H₁ H₂ a : ℝ} (hsupp : ∀ᵐ h ∂μ, h ∈ Set.Icc H₁ H₂) (ha : 0 < a) :
    Integrable (fun h : ℝ ↦ a ^ (2 * h)) μ := by
  have hcont : ContinuousOn (fun h : ℝ ↦ a ^ (2 * h)) (Set.Icc H₁ H₂) :=
    (continuous_const.rpow (continuous_const.mul continuous_id)
      fun _ ↦ Or.inl ha.ne').continuousOn
  rw [← integrableOn_univ]
  exact hcont.integrableOn_Icc.congr_set_ae (ae_eq_univ.mpr (ae_iff.mp hsupp)).symm

private lemma fbmreACVF_eq_half_msd_of_ae_mem_Icc {μ : Measure ℝ} [IsFiniteMeasure μ]
    {H₁ H₂ τ Δ : ℝ} (hsupp : ∀ᵐ h ∂μ, h ∈ Set.Icc H₁ H₂)
    (hτ : 0 < τ) (hsum : 0 < τ + Δ) (hdiff : τ ≠ Δ) :
    fbmreACVF μ τ Δ =
      (1 / 2 : ℝ) * (fbmreMSD μ (τ + Δ) + fbmreMSD μ |τ - Δ|) - fbmreMSD μ τ := by
  have hi1 := integrable_rpow_of_ae_mem_Icc hsupp hsum
  have hi2 := integrable_rpow_of_ae_mem_Icc hsupp (abs_pos.mpr (sub_ne_zero.mpr hdiff))
  have hi3 := integrable_rpow_of_ae_mem_Icc hsupp hτ
  have hmsd : ∀ a : ℝ, 0 < a → fbmreMSD μ a = ∫ h, a ^ (2 * h) ∂μ := fun a ha ↦ by
    rw [fbmreMSD_apply, mgf]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
    simp only [id_eq]
    rw [Real.rpow_def_of_pos ha]; ring_nf
  rw [fbmreACVF_apply, hmsd (τ + Δ) hsum,
    hmsd |τ - Δ| (abs_pos.mpr (sub_ne_zero.mpr hdiff)), hmsd τ hτ]
  have h_eq : (fun h : ℝ ↦ fgnACVF h τ Δ) =
      fun h : ℝ ↦ (1 / 2 : ℝ) * ((τ + Δ) ^ (2 * h) + |τ - Δ| ^ (2 * h)) - τ ^ (2 * h) := by
    ext h; simp only [fgnACVF_apply]; ring
  rw [h_eq, integral_sub
      (f := fun h : ℝ ↦ (1 / 2 : ℝ) * ((τ + Δ) ^ (2 * h) + |τ - Δ| ^ (2 * h)))
      (g := fun h : ℝ ↦ τ ^ (2 * h)) ((hi1.add hi2).const_mul (1 / 2 : ℝ)) hi3,
    integral_const_mul, integral_add hi1 hi2]

private lemma tendsto_log_pow_mul_rpow_neg_atTop (k : ℕ) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x : ℝ ↦ (Real.log x) ^ k * x ^ (-p)) atTop (𝓝 0) := by
  have ho : (fun x : ℝ ↦ (Real.log x) ^ (k : ℝ)) =o[atTop] fun x : ℝ ↦ x ^ p :=
    isLittleO_log_rpow_rpow_atTop (k : ℝ) hp
  refine ho.tendsto_div_nhds_zero.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.rpow_natCast, Real.rpow_neg hx.le, div_eq_mul_inv]

private lemma tendsto_one_div_nhdsGT_zero :
    Tendsto (fun τ : ℝ ↦ 1 / τ) (𝓝[>] 0) atTop :=
  tendsto_inv_nhdsGT_zero.congr fun τ ↦ (one_div τ).symm

/-! ### Part 1: Compiled-Source Discrepancy Definitions and Counterexamples -/

/-- Unscaled uniform ACVF formula printed in `Chaos_text.tex` Section 3.2 `\label{acvf_unif}`
(ll. 364–366), which omits a factor of `1 / 2` from the true ACVF. -/
@[expose]
noncomputable def paperUniformACVF (H₁ H₂ τ Δ : ℝ) : ℝ :=
  1 / (2 * (H₂ - H₁)) *
      ((τ + Δ) ^ (2 * H₂) / Real.log (τ + Δ) + |τ - Δ| ^ (2 * H₂) / Real.log |τ - Δ|) -
    1 / (2 * (H₂ - H₁)) *
      ((τ + Δ) ^ (2 * H₁) / Real.log (τ + Δ) + |τ - Δ| ^ (2 * H₁) / Real.log |τ - Δ|) -
    1 / (H₂ - H₁) * (τ ^ (2 * H₂) / Real.log τ - τ ^ (2 * H₁) / Real.log τ)

/-- Unapplied definitional equation for `paperUniformACVF`. -/
theorem paperUniformACVF_def :
    paperUniformACVF = fun H₁ H₂ τ Δ ↦
      1 / (2 * (H₂ - H₁)) *
          ((τ + Δ) ^ (2 * H₂) / Real.log (τ + Δ) + |τ - Δ| ^ (2 * H₂) / Real.log |τ - Δ|) -
        1 / (2 * (H₂ - H₁)) *
          ((τ + Δ) ^ (2 * H₁) / Real.log (τ + Δ) + |τ - Δ| ^ (2 * H₁) / Real.log |τ - Δ|) -
        1 / (H₂ - H₁) * (τ ^ (2 * H₂) / Real.log τ - τ ^ (2 * H₁) / Real.log τ) :=
  rfl

/-- Applied definitional equation for `paperUniformACVF`. -/
@[simp]
theorem paperUniformACVF_apply (H₁ H₂ τ Δ : ℝ) :
    paperUniformACVF H₁ H₂ τ Δ =
      1 / (2 * (H₂ - H₁)) *
          ((τ + Δ) ^ (2 * H₂) / Real.log (τ + Δ) + |τ - Δ| ^ (2 * H₂) / Real.log |τ - Δ|) -
        1 / (2 * (H₂ - H₁)) *
          ((τ + Δ) ^ (2 * H₁) / Real.log (τ + Δ) + |τ - Δ| ^ (2 * H₁) / Real.log |τ - Δ|) -
        1 / (H₂ - H₁) * (τ ^ (2 * H₂) / Real.log τ - τ ^ (2 * H₁) / Real.log τ) :=
  rfl

/-- For all valid `(H₁, H₂, τ, Δ)`, the formula printed in `\label{acvf_unif}` is exactly twice
the true uniform FBMRE increment ACVF. -/
theorem paperUniformACVF_eq_two_mul_fbmreACVF {H₁ H₂ τ Δ : ℝ} (hH : H₁ < H₂)
    (hτ : 0 < τ) (hτ₁ : τ ≠ 1) (hsum₀ : 0 < τ + Δ) (hsum₁ : τ + Δ ≠ 1)
    (hdiff₀ : τ ≠ Δ) (hdiff₁ : |τ - Δ| ≠ 1) :
    paperUniformACVF H₁ H₂ τ Δ = 2 * fbmreACVF (uniformHurstMeasure H₁ H₂) τ Δ := by
  rw [paperUniformACVF_apply,
    uniformHurstMeasure_fbmreACVF hH hτ hτ₁ hsum₀ hsum₁ hdiff₀ hdiff₁]
  field_simp [(sub_pos.mpr hH).ne']; ring

/-- **Note 2 counterexample (`\label{acvf_unif}`, ll. 364–366)**: at `H₁ = 1 / 4`, `H₂ = 3 / 4`,
`τ = 3`, `Δ = 1`, the true uniform ACVF is strictly positive while the paper's formula equals
twice the true value and therefore disagrees with `fbmreACVF`. -/
theorem erratum_acvf_unif_counterexample :
    0 < fbmreACVF (uniformHurstMeasure (1 / 4) (3 / 4)) 3 1 ∧
      paperUniformACVF (1 / 4) (3 / 4) 3 1 =
        2 * fbmreACVF (uniformHurstMeasure (1 / 4) (3 / 4)) 3 1 ∧
      fbmreACVF (uniformHurstMeasure (1 / 4) (3 / 4)) 3 1 ≠
        paperUniformACVF (1 / 4) (3 / 4) 3 1 := by
  have h_twice : paperUniformACVF (1 / 4) (3 / 4) 3 1 =
      2 * fbmreACVF (uniformHurstMeasure (1 / 4) (3 / 4)) 3 1 :=
    paperUniformACVF_eq_two_mul_fbmreACVF (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_val : fbmreACVF (uniformHurstMeasure (1 / 4) (3 / 4)) 3 1 =
      (3 + Real.sqrt 2) / (2 * Real.log 2) - 2 * Real.sqrt 3 / Real.log 3 := by
    rw [uniformHurstMeasure_fbmreACVF (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [show |(3 : ℝ) - 1| = 2 by norm_num]
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have h32 {x : ℝ} (hx : 0 < x) : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one,
        Real.sqrt_eq_rpow]
    rw [hlog4, h32 (by norm_num), h32 (by norm_num), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have hl2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
    have hl3 : Real.log 3 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
    field_simp [hl2, hl3]; ring
  have h_pos : 0 < fbmreACVF (uniformHurstMeasure (1 / 4) (3 / 4)) 3 1 := by
    rw [h_val, sub_pos, div_lt_div_iff₀ (Real.log_pos (by norm_num))
      (mul_pos two_pos (Real.log_pos (by norm_num)))]
    have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hlog2_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have hlog3_lo : 11 * (0.6931471803 : ℝ) / 7 < Real.log 3 := by
      have hlog_pow := Real.log_lt_log (by positivity) (by norm_num : (2 : ℝ) ^ (11 : ℕ) < 3 ^ 7)
      rw [Real.log_pow, Real.log_pow] at hlog_pow; push_cast at hlog_pow; linarith
    have hsqrt2_lo : 1414 / 1000 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hsqrt3_hi : Real.sqrt 3 < 17321 / 10000 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 3]
  exact ⟨h_pos, h_twice, by linarith⟩

/-- Short-lag uniform ACVF asymptotic formula printed in Appendix B `\label{app_unif}`
(ll. 907–908), which drops the factor `1 / 2` and uses `log Δ` instead of `log(1 / τ)`. -/
@[expose]
noncomputable def paperUniformShortLagACVF (H₁ H₂ τ Δ : ℝ) : ℝ :=
  1 / ((H₂ - H₁) * Real.log Δ) *
    (Δ ^ (2 * H₂) * (1 - (τ / Δ) ^ (2 * H₂)) - Δ ^ (2 * H₁) * (1 - (τ / Δ) ^ (2 * H₁)))

/-- Long-lag uniform ACVF asymptotic formula printed in Appendix B `\label{app_unif}`
(ll. 911–912), which omits the factor `1 / 2`. -/
@[expose]
noncomputable def paperUniformLongLagACVF (H₁ H₂ τ Δ : ℝ) : ℝ :=
  Δ ^ 2 / ((H₂ - H₁) * Real.log τ) *
    (H₂ * (2 * H₂ - 1) * τ ^ (2 * (H₂ - 1)) - H₁ * (2 * H₁ - 1) * τ ^ (2 * (H₁ - 1)))

/-- **Note 3a counterexample (Appendix B `\label{app_unif}`, ll. 907–908)**: at `H₁ = 1 / 4`,
`H₂ = 3 / 4`, `Δ = 2`, the paper's short-lag RHS converges as `τ → 0⁺` to the nonzero constant
`2 * (2 ^ (3 / 2) - 2 ^ (1 / 2)) / log 2 = 2 * C_ℋ(0, 2)`, whereas `C_ℋ(0, 2) - C_ℋ(τ, 2) → 0`
strictly faster by a `1 / log(1 / τ)` factor, so the ratio of the true drop to the paper's drop
tends to `0 ≠ 1`. -/
theorem erratum_appB_shortLag_counterexample :
    let L₀ := 2 * ((2 : ℝ) ^ (3 / 2 : ℝ) - (2 : ℝ) ^ (1 / 2 : ℝ)) / Real.log 2
    L₀ ≠ 0 ∧
      paperUniformShortLagACVF (1 / 4) (3 / 4) 0 2 =
        2 * fbmreACVF (uniformHurstMeasure (1 / 4) (3 / 4)) 0 2 ∧
      Tendsto (fun τ : ℝ ↦ paperUniformShortLagACVF (1 / 4) (3 / 4) τ 2)
        (𝓝[>] 0) (𝓝 L₀) ∧
      Tendsto
        (fun τ : ℝ ↦
          fbmreACVF (uniformHurstMeasure (1 / 4) (3 / 4)) 0 2 -
            fbmreACVF (uniformHurstMeasure (1 / 4) (3 / 4)) τ 2)
        (𝓝[>] 0) (𝓝 0) ∧
      Tendsto
        (fun τ : ℝ ↦
          (fbmreACVF (uniformHurstMeasure (1 / 4) (3 / 4)) 0 2 -
              fbmreACVF (uniformHurstMeasure (1 / 4) (3 / 4)) τ 2) /
            (paperUniformShortLagACVF (1 / 4) (3 / 4) 0 2 -
              paperUniformShortLagACVF (1 / 4) (3 / 4) τ 2))
        (𝓝[>] 0) (𝓝 0) := by
  intro L₀
  have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  have hpow_lt : (2 : ℝ) ^ (1 / 2 : ℝ) < (2 : ℝ) ^ (3 / 2 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hL₀_ne : L₀ ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hpow_lt.ne')) hlog2
  have h0_paper : paperUniformShortLagACVF (1 / 4) (3 / 4) 0 2 = L₀ := by
    dsimp [paperUniformShortLagACVF, L₀]
    rw [zero_div, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
    field_simp [hlog2]; norm_num
  have h0_true : fbmreACVF (uniformHurstMeasure (1 / 4) (3 / 4)) 0 2 =
      ((2 : ℝ) ^ (3 / 2 : ℝ) - (2 : ℝ) ^ (1 / 2 : ℝ)) / Real.log 2 := by
    rw [uniformHurstMeasure_fbmreACVF_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    field_simp [hlog2]; norm_num
  have h_twice : paperUniformShortLagACVF (1 / 4) (3 / 4) 0 2 =
      2 * fbmreACVF (uniformHurstMeasure (1 / 4) (3 / 4)) 0 2 := by
    rw [h0_paper, h0_true]; dsimp [L₀]; ring
  have hr (y : ℝ) (hy : 0 < y) : Tendsto (fun τ : ℝ ↦ (τ / 2) ^ y) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun τ : ℝ ↦ (τ / 2) ^ y) 0 :=
      (continuous_id.div_const 2).continuousAt.rpow_const (Or.inr hy.le)
    simpa [Real.zero_rpow hy.ne'] using hc.mono_left nhdsWithin_le_nhds
  have h_lim_paper : Tendsto (fun τ : ℝ ↦ paperUniformShortLagACVF (1 / 4) (3 / 4) τ 2)
      (𝓝[>] 0) (𝓝 L₀) := by
    have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub (hr (3 / 2) (by norm_num))).const_mul
      ((2 : ℝ) ^ (3 / 2 : ℝ))).sub
      (((tendsto_const_nhds (x := (1 : ℝ))).sub (hr (1 / 2) (by norm_num))).const_mul
        ((2 : ℝ) ^ (1 / 2 : ℝ)))
    have h2 := h1.const_mul (1 / ((3 / 4 - 1 / 4 : ℝ) * Real.log 2))
    rw [show 1 / ((3 / 4 - 1 / 4 : ℝ) * Real.log 2) *
        ((2 : ℝ) ^ (3 / 2 : ℝ) * (1 - 0) - (2 : ℝ) ^ (1 / 2 : ℝ) * (1 - 0)) = L₀ by
      dsimp [L₀]; field_simp [hlog2]; ring] at h2
    exact h2.congr fun τ ↦ by dsimp [paperUniformShortLagACVF]; norm_num
  have h_asymp := uniformHurstMeasure_fbmreACVF_tendsto_nhdsGT_zero
    (H₁ := 1 / 4) (H₂ := 3 / 4) (Δ := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hinv_log : Tendsto (fun τ : ℝ ↦ (Real.log (1 / τ))⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_one_div_nhdsGT_zero)
  have h_den_tendsto : Tendsto
      (fun τ : ℝ ↦ τ ^ (2 * (1 / 4 : ℝ)) / (2 * (3 / 4 - 1 / 4) * Real.log (1 / τ)))
      (𝓝[>] 0) (𝓝 0) := by
    have hpow : Tendsto (fun τ : ℝ ↦ τ ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
        (continuousAt_rpow_const 0 (1 / 2) (Or.inr (by norm_num))).mono_left nhdsWithin_le_nhds
    have hm := hpow.mul hinv_log; rw [mul_zero] at hm
    exact hm.congr fun τ ↦ by norm_num [div_eq_mul_inv]
  have h_true_zero : Tendsto (fun τ : ℝ ↦ fbmreACVF (uniformHurstMeasure (1 / 4) (3 / 4)) 0 2 -
      fbmreACVF (uniformHurstMeasure (1 / 4) (3 / 4)) τ 2) (𝓝[>] 0) (𝓝 0) := by
    have hprod := h_asymp.mul h_den_tendsto; rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with τ hτ
    have : 0 < Real.log (1 / τ) := Real.log_pos (one_lt_one_div hτ.1 hτ.2)
    exact div_mul_cancel₀ _ (div_ne_zero (Real.rpow_pos_of_pos hτ.1 _).ne' (by positivity))
  have h_ratio_zero : Tendsto
      (fun τ : ℝ ↦
        (fbmreACVF (uniformHurstMeasure (1 / 4) (3 / 4)) 0 2 -
            fbmreACVF (uniformHurstMeasure (1 / 4) (3 / 4)) τ 2) /
          (paperUniformShortLagACVF (1 / 4) (3 / 4) 0 2 -
            paperUniformShortLagACVF (1 / 4) (3 / 4) τ 2))
      (𝓝[>] 0) (𝓝 0) := by
    have h_scale_ratio : Tendsto
        (fun τ : ℝ ↦
          (τ ^ (2 * (1 / 4 : ℝ)) / (2 * (3 / 4 - 1 / 4) * Real.log (1 / τ))) /
            (paperUniformShortLagACVF (1 / 4) (3 / 4) 0 2 -
              paperUniformShortLagACVF (1 / 4) (3 / 4) τ 2))
        (𝓝[>] 0) (𝓝 0) := by
      have h_pref : Tendsto (fun τ : ℝ ↦ Real.log 2 / (2 * (τ - 1)))
          (𝓝[>] 0) (𝓝 (Real.log 2 / (2 * ((0 : ℝ) - 1)))) :=
        tendsto_const_nhds.div ((continuous_const.mul (continuous_id.sub
          continuous_const)).continuousAt.mono_left nhdsWithin_le_nhds) (by norm_num)
      have h_b := h_pref.mul hinv_log; rw [mul_zero] at h_b
      refine h_b.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with τ hτ
      have hτ0 : 0 < τ := hτ.1; have hτ_sub : τ - 1 ≠ 0 := by linarith [hτ.2]
      have hlog_ne : Real.log (1 / τ) ≠ 0 := (Real.log_pos (one_lt_one_div hτ0 hτ.2)).ne'
      have h_τ_paper : paperUniformShortLagACVF (1 / 4) (3 / 4) τ 2 =
          2 / Real.log 2 * (((2 : ℝ) ^ (3 / 2 : ℝ) - τ ^ (3 / 2 : ℝ)) -
            ((2 : ℝ) ^ (1 / 2 : ℝ) - τ ^ (1 / 2 : ℝ))) := by
        dsimp [paperUniformShortLagACVF]; norm_num
        rw [Real.div_rpow hτ0.le (by norm_num), Real.div_rpow hτ0.le (by norm_num)]
        have hp3 : (2 : ℝ) ^ (3 / 2 : ℝ) * (1 - τ ^ (3 / 2 : ℝ) / (2 : ℝ) ^ (3 / 2 : ℝ)) =
            (2 : ℝ) ^ (3 / 2 : ℝ) - τ ^ (3 / 2 : ℝ) := by
          rw [mul_sub, mul_one, mul_div_cancel₀ _ (Real.rpow_pos_of_pos (by norm_num) _).ne']
        have hp1 : (2 : ℝ) ^ (1 / 2 : ℝ) * (1 - τ ^ (1 / 2 : ℝ) / (2 : ℝ) ^ (1 / 2 : ℝ)) =
            (2 : ℝ) ^ (1 / 2 : ℝ) - τ ^ (1 / 2 : ℝ) := by
          rw [mul_sub, mul_one, mul_div_cancel₀ _ (Real.rpow_pos_of_pos (by norm_num) _).ne']
        rw [hp3, hp1]; field_simp [hlog2]
      have h_den_eq : paperUniformShortLagACVF (1 / 4) (3 / 4) 0 2 -
          paperUniformShortLagACVF (1 / 4) (3 / 4) τ 2 =
          (2 / Real.log 2) * (τ - 1) * τ ^ (1 / 2 : ℝ) := by
        rw [h0_paper, h_τ_paper]
        have hp_τ : τ ^ (3 / 2 : ℝ) = τ * τ ^ (1 / 2 : ℝ) := by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hτ0, Real.rpow_one]
        dsimp [L₀]; rw [hp_τ]; field_simp [hlog2]; ring
      rw [h_den_eq, show (2 : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num,
        show (3 / 4 - 1 / 4 : ℝ) = 1 / 2 by norm_num]
      field_simp [hlog2, hlog_ne, (Real.rpow_pos_of_pos hτ0 (1 / 2)).ne', hτ_sub]
    have hq := h_asymp.mul h_scale_ratio; rw [one_mul] at hq
    refine hq.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with τ hτ
    have : 0 < Real.log (1 / τ) := Real.log_pos (one_lt_one_div hτ.1 hτ.2)
    exact div_mul_div_cancel₀ (div_ne_zero (Real.rpow_pos_of_pos hτ.1 _).ne' (by positivity))
  exact ⟨hL₀_ne, h_twice, h_lim_paper, h_true_zero, h_ratio_zero⟩

/-- **Note 3b counterexample (Appendix B `\label{app_unif}`, ll. 911–912)**: for any
`0 < H₁ < H₂ < 1` with `H₂ ≠ 1 / 2` and `Δ > 0`, the ratio of the true uniform ACVF to the
paper's Appendix B long-lag formula converges as `τ → ∞` to `1 / 2 ≠ 1` because a factor of
`1 / 2` was omitted. -/
theorem erratum_appB_longLag_counterexample {H₁ H₂ Δ : ℝ}
    (hH₁ : 0 < H₁) (hH : H₁ < H₂) (hH₂ : H₂ < 1) (hH₂_ne : H₂ ≠ 1 / 2) (hΔ : 0 < Δ) :
    Tendsto (fun τ : ℝ ↦ fbmreACVF (uniformHurstMeasure H₁ H₂) τ Δ /
      paperUniformLongLagACVF H₁ H₂ τ Δ) atTop (𝓝 (1 / 2)) ∧
      (1 / 2 : ℝ) ≠ 1 := by
  refine ⟨?_, by norm_num⟩
  have h_true := uniformHurstMeasure_fbmreACVF_tendsto_atTop hH₁ hH hH₂ hH₂_ne hΔ
  have h_sub : Tendsto
      (fun τ : ℝ ↦ 1 - (H₁ * (2 * H₁ - 1) / (H₂ * (2 * H₂ - 1))) * τ ^ (-(2 * (H₂ - H₁))))
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_rpow_neg_atTop (by linarith : 0 < 2 * (H₂ - H₁))).const_mul _)
  have h_quo := (h_true.div h_sub one_ne_zero).div_const 2
  rw [div_one, show (1 : ℝ) / 2 = 1 / 2 by norm_num] at h_quo
  refine h_quo.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with τ hτ1
  have hτ0 : 0 < τ := lt_trans zero_lt_one hτ1
  have hlog : Real.log τ ≠ 0 := (Real.log_pos hτ1).ne'
  have hH₂_pos : 0 < H₂ := lt_trans hH₁ hH
  have h2H₂_ne : 2 * H₂ - 1 ≠ 0 := fun heq ↦ hH₂_ne (by linarith)
  have h_den_eq : paperUniformLongLagACVF H₁ H₂ τ Δ =
      2 * (Δ ^ 2 * H₂ * (2 * H₂ - 1) * τ ^ (2 * (H₂ - 1)) / (2 * (H₂ - H₁) * Real.log τ)) *
        (1 - (H₁ * (2 * H₁ - 1) / (H₂ * (2 * H₂ - 1))) * τ ^ (-(2 * (H₂ - H₁)))) := by
    dsimp [paperUniformLongLagACVF]
    have hpow_eq : τ ^ (2 * (H₂ - 1)) * τ ^ (-(2 * (H₂ - H₁))) = τ ^ (2 * (H₁ - 1)) := by
      rw [← Real.rpow_add hτ0]; congr 1; ring
    have h2H₂_ne' : -1 + H₂ * 2 ≠ 0 := fun h ↦ h2H₂_ne (by linarith)
    rw [← hpow_eq]
    field_simp [(sub_pos.mpr hH).ne', hlog, hH₂_pos.ne', h2H₂_ne, h2H₂_ne']
    linear_combination
      -(H₁ * τ ^ (-((H₂ - H₁) * 2)) - 2 * H₁ ^ 2 * τ ^ (-((H₂ - H₁) * 2))) *
        mul_inv_cancel₀ h2H₂_ne'
  dsimp only [Pi.div_apply]
  rw [h_den_eq, div_div, div_div]
  congr 1; ring

/-- Short-time MSD asymptotic formula printed in Section 3.3 `\label{beta_small}` (l. 417),
which writes `Γ(α)` instead of `Γ(β)` in the denominator. -/
@[expose]
noncomputable def paperBetaSmallMSD (H₁ H₂ α β t : ℝ) : ℝ :=
  Real.Gamma (α + β) * t ^ (2 * H₁) / (Real.Gamma α * (2 * (H₂ - H₁) * Real.log (1 / t)) ^ α)

/-- Corrected short-time MSD asymptotic formula for the Beta distribution on `[H₁, H₂]`
(with `Γ(β)` in the denominator, matching `\label{beta_small_1}` at `H₁ = 0, H₂ = 1`). -/
@[expose]
noncomputable def trueBetaSmallMSD (H₁ H₂ α β t : ℝ) : ℝ :=
  Real.Gamma (α + β) * t ^ (2 * H₁) / (Real.Gamma β * (2 * (H₂ - H₁) * Real.log (1 / t)) ^ α)

/-- Helper: exact closed-form MGF of `betaIntervalHurstMeasure H₁ H₂ 1 3` (density
`3 (1 - u)^2` on `(0, 1)`) for `s ≠ 0`. -/
private lemma betaInterval_one_three_mgf {H₁ H₂ s : ℝ} (hH : H₁ < H₂) (hs : s ≠ 0) :
    mgf id (betaIntervalHurstMeasure H₁ H₂ 1 3) s =
      Real.exp (s * H₁) *
        (6 * Real.exp (s * (H₂ - H₁)) / (s * (H₂ - H₁)) ^ 3 -
          3 / (s * (H₂ - H₁)) - 6 / (s * (H₂ - H₁)) ^ 2 - 6 / (s * (H₂ - H₁)) ^ 3) := by
  rw [mgf, betaIntervalHurstMeasure_apply, ProbabilityTheory.fourParamBetaMeasure_def]
  simp only [id_eq]
  have hmeas : AEMeasurable (fun x : ℝ ↦ H₁ + (H₂ - H₁) * x) (betaMeasure 1 3) :=
    (measurable_const.add (measurable_const.mul measurable_id)).aemeasurable
  have hint_fn : StronglyMeasurable (fun h : ℝ ↦ Real.exp (s * h)) :=
    ((continuous_const.mul continuous_id).rexp).stronglyMeasurable
  rw [integral_map hmeas hint_fn.aestronglyMeasurable,
    TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul (by norm_num) (by norm_num),
    ProbabilityTheory.beta_one_left (by norm_num : (0 : ℝ) < 3),
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  simp only [smul_eq_mul, one_div_one_div]
  have h_simp_int : ∫ x in (0 : ℝ)..1,
      (x ^ ((1 : ℝ) - 1) * (1 - x) ^ ((3 : ℝ) - 1)) * Real.exp (s * (H₁ + (H₂ - H₁) * x)) =
      ∫ x in (0 : ℝ)..1, (1 - x) ^ 2 * Real.exp (s * (H₁ + (H₂ - H₁) * x)) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [sub_self, Real.rpow_zero, one_mul, show (3 : ℝ) - 1 = 2 by norm_num, Real.rpow_two]
  rw [h_simp_int, ← intervalIntegral.integral_const_mul]
  set z := s * (H₂ - H₁)
  have hz : z ≠ 0 := mul_ne_zero hs (sub_pos.mpr hH).ne'
  have h_fac : ∫ x in (0 : ℝ)..1, (3 : ℝ) * ((1 - x) ^ 2 * Real.exp (s * (H₁ + (H₂ - H₁) * x))) =
      Real.exp (s * H₁) * ∫ x in (0 : ℝ)..1, 3 * (1 - x) ^ 2 * Real.exp (z * x) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hexp : Real.exp (s * (H₁ + (H₂ - H₁) * x)) = Real.exp (s * H₁) * Real.exp (z * x) := by
      rw [← Real.exp_add]; congr 1; dsimp [z]; ring
    rw [hexp]; ring
  rw [h_fac]
  congr 1
  let F : ℝ → ℝ := fun x ↦
    (3 * (1 - x) ^ 2 / z + 6 * (1 - x) / z ^ 2 + 6 / z ^ 3) * Real.exp (z * x)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (3 * (1 - x) ^ 2 * Real.exp (z * x)) x := fun x _ ↦ by
    have hp : HasDerivAt (fun u : ℝ ↦ 3 * (1 - u) ^ 2 / z + 6 * (1 - u) / z ^ 2 + 6 / z ^ 3)
        (-6 * (1 - x) / z - 6 / z ^ 2) x := by
      have d1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub 1
      have d2 : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ 2) (2 * (1 - x) ^ 1 * -1) x :=
        d1.pow 2
      exact (((d2.const_mul 3).div_const z).add ((d1.const_mul 6).div_const (z ^ 2))).add_const _
        |>.congr_deriv (by field_simp [hz]; ring)
    have he : HasDerivAt (fun u : ℝ ↦ Real.exp (z * u)) (Real.exp (z * x) * z) x := by
      simpa using ((hasDerivAt_id x).const_mul z).exp
    exact (hp.mul he).congr_deriv (by field_simp [hz]; ring)
  have hcont : Continuous (fun x : ℝ ↦ 3 * (1 - x) ^ 2 * Real.exp (z * x)) :=
    (continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).mul
      ((continuous_const.mul continuous_id).rexp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.continuousOn.intervalIntegrable]
  dsimp [F]
  field_simp [hz]
  rw [mul_zero, Real.exp_zero]; ring

/-- **Note 4 counterexample (Section 3.3 `\label{beta_small}`, l. 417)**: at `H₁ = 1 / 4`,
`H₂ = 3 / 4`, `α = 1`, `β = 3`, we have `Γ(1) = 1 ≠ 2 = Γ(3)`, so the paper's short-time MSD
formula is twice the true leading term and `fbmreMSD μ t / paperBetaSmallMSD ... t → 1 / 2 ≠ 1`
as `t → 0⁺`, whereas `fbmreMSD μ t / trueBetaSmallMSD ... t → 1`. -/
theorem erratum_beta_small_msd_counterexample :
    Real.Gamma 1 = 1 ∧ Real.Gamma 3 = 2 ∧
      Tendsto
        (fun t : ℝ ↦
          fbmreMSD (betaIntervalHurstMeasure (1 / 4) (3 / 4) 1 3) t /
            trueBetaSmallMSD (1 / 4) (3 / 4) 1 3 t)
        (𝓝[>] 0) (𝓝 1) ∧
      Tendsto
        (fun t : ℝ ↦
          fbmreMSD (betaIntervalHurstMeasure (1 / 4) (3 / 4) 1 3) t /
            paperBetaSmallMSD (1 / 4) (3 / 4) 1 3 t)
        (𝓝[>] 0) (𝓝 (1 / 2)) ∧
      (1 / 2 : ℝ) ≠ 1 := by
  have hG1 : Real.Gamma 1 = 1 := Real.Gamma_one
  have hG3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_two]
    norm_num
  have hG4 : Real.Gamma (1 + 3) = 6 := by
    rw [show (1 + 3 : ℝ) = 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG3]; norm_num
  have h_true_lim : Tendsto
      (fun t : ℝ ↦
        fbmreMSD (betaIntervalHurstMeasure (1 / 4) (3 / 4) 1 3) t /
          trueBetaSmallMSD (1 / 4) (3 / 4) 1 3 t)
      (𝓝[>] 0) (𝓝 1) := by
    have h_u_top : Tendsto (fun t : ℝ ↦ Real.log (1 / t)) (𝓝[>] 0) atTop :=
      Real.tendsto_log_atTop.comp tendsto_one_div_nhdsGT_zero
    have h_u_inv : Tendsto (fun t : ℝ ↦ (Real.log (1 / t))⁻¹) (𝓝[>] 0) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp h_u_top
    have h_exp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-Real.log (1 / t))) (𝓝[>] 0) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp h_u_top)
    have h_poly : Tendsto
        (fun t : ℝ ↦
          1 - 2 * (Real.log (1 / t))⁻¹ + 2 * (Real.log (1 / t))⁻¹ ^ 2 -
            2 * Real.exp (-Real.log (1 / t)) * (Real.log (1 / t))⁻¹ ^ 2)
        (𝓝[>] 0) (𝓝 1) := by
      have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub (h_u_inv.const_mul 2)).add
        ((h_u_inv.pow 2).const_mul 2)).sub ((h_exp_lim.const_mul 2).mul (h_u_inv.pow 2))
      simpa using h1
    refine h_poly.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have ht0 : 0 < t := ht.1
    have hlog_neg : Real.log t < 0 := Real.log_neg ht0 ht.2
    have hu_pos : 0 < Real.log (1 / t) := Real.log_pos (one_lt_one_div ht0 ht.2)
    have h2log : 2 * Real.log t ≠ 0 := mul_ne_zero two_ne_zero hlog_neg.ne
    rw [fbmreMSD_apply, betaInterval_one_three_mgf (by norm_num) h2log]
    dsimp [trueBetaSmallMSD]
    rw [hG4, hG3]
    have hz_eq : (2 * Real.log t) * (3 / 4 - 1 / 4 : ℝ) = -Real.log (1 / t) := by
      rw [Real.log_div one_ne_zero ht0.ne', Real.log_one]; ring
    have hexp_h1 : Real.exp ((2 * Real.log t) * (1 / 4 : ℝ)) = t ^ (2 * (1 / 4 : ℝ)) := by
      rw [Real.rpow_def_of_pos ht0]; congr 1; ring
    have hden_eq : 2 * (3 / 4 - 1 / 4 : ℝ) * Real.log (1 / t) = Real.log (1 / t) := by ring
    rw [hz_eq, hexp_h1, hden_eq, Real.rpow_one]
    have ht_pow_ne : t ^ (2 * (1 / 4 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos ht0 _).ne'
    field_simp [hu_pos.ne', ht_pow_ne]; ring
  have h_paper_lim : Tendsto
      (fun t : ℝ ↦
        fbmreMSD (betaIntervalHurstMeasure (1 / 4) (3 / 4) 1 3) t /
          paperBetaSmallMSD (1 / 4) (3 / 4) 1 3 t)
      (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have h_half := h_true_lim.div_const 2
    rw [one_div] at h_half
    refine h_half.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hu_pos : 0 < Real.log (1 / t) := Real.log_pos (one_lt_one_div ht.1 ht.2)
    have ht_pow_ne : t ^ (2 * (1 / 4 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos ht.1 _).ne'
    dsimp [trueBetaSmallMSD, paperBetaSmallMSD]
    rw [hG4, hG3, hG1]
    field_simp [hu_pos.ne', ht_pow_ne]
  exact ⟨hG1, hG3, h_true_lim, h_paper_lim, by norm_num⟩

/-- Large-step (`Δ ≫ τ ≫ 1`) ACVF asymptotic formula printed in Appendix D (l. 976), which
writes `Γ(β)` instead of `Γ(α)` in the prefactor denominator. -/
@[expose]
noncomputable def paperBetaLargeStepACVF (H₁ H₂ α β τ Δ : ℝ) : ℝ :=
  Real.Gamma (α + β) / (Real.Gamma β * (2 * (H₂ - H₁)) ^ β) *
    (Δ ^ (2 * H₂) / Real.log Δ ^ β) *
    (1 - (τ / Δ) ^ (2 * H₂) * (Real.log Δ ^ β / Real.log τ ^ β))

/-- Corrected large-step (`Δ ≫ τ ≫ 1`) ACVF asymptotic formula (with `Γ(α)` instead of `Γ(β)`
in the prefactor denominator). -/
@[expose]
noncomputable def trueBetaLargeStepACVF (H₁ H₂ α β τ Δ : ℝ) : ℝ :=
  Real.Gamma (α + β) / (Real.Gamma α * (2 * (H₂ - H₁)) ^ β) *
    (Δ ^ (2 * H₂) / Real.log Δ ^ β) *
    (1 - (τ / Δ) ^ (2 * H₂) * (Real.log Δ ^ β / Real.log τ ^ β))

/-- **Note 5 counterexample (Appendix D, l. 976)**: at `H₁ = 1 / 4`, `H₂ = 3 / 4`, `α = 1`,
`β = 3`, we have `Γ(3) = 2 ≠ 1 = Γ(1)`, so for fixed `τ = 2` and `Δ → ∞` (`Δ ≫ τ ≫ 1`), the
ratio of the true ACVF to the paper's l. 976 formula converges to `2 ≠ 1`, whereas the ratio to
the corrected formula with `Γ(α)` converges to `1`. -/
theorem erratum_beta_largeStep_acvf_counterexample :
    Real.Gamma 3 = 2 ∧ Real.Gamma 1 = 1 ∧
      Tendsto
        (fun Δ : ℝ ↦
          fbmreACVF (betaIntervalHurstMeasure (1 / 4) (3 / 4) 1 3) 2 Δ /
            trueBetaLargeStepACVF (1 / 4) (3 / 4) 1 3 2 Δ)
        atTop (𝓝 1) ∧
      Tendsto
        (fun Δ : ℝ ↦
          fbmreACVF (betaIntervalHurstMeasure (1 / 4) (3 / 4) 1 3) 2 Δ /
            paperBetaLargeStepACVF (1 / 4) (3 / 4) 1 3 2 Δ)
        atTop (𝓝 2) ∧
      (2 : ℝ) ≠ 1 := by
  have hG1 : Real.Gamma 1 = 1 := Real.Gamma_one
  have hG3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_two]
    norm_num
  have hG4 : Real.Gamma (1 + 3) = 6 := by
    rw [show (1 + 3 : ℝ) = 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG3]; norm_num
  let μ := betaIntervalHurstMeasure (1 / 4) (3 / 4) 1 3
  have hprob : IsProbabilityMeasure μ :=
    ProbabilityTheory.isProbabilityMeasure_fourParamBetaMeasure (by norm_num) (by norm_num) _ _
  have hsupp : ∀ᵐ h ∂μ, h ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) :=
    ProbabilityTheory.ae_mem_Icc_fourParamBetaMeasure (by norm_num)
  have h_msd_asymp : Tendsto
      (fun x : ℝ ↦ fbmreMSD μ x / (6 * x ^ (3 / 2 : ℝ) / Real.log x ^ 3)) atTop (𝓝 1) := by
    have h_poly : Tendsto
        (fun x : ℝ ↦
          1 - (1 / 2 : ℝ) * ((Real.log x) ^ 2 * x ^ (-(1 : ℝ))) -
            (Real.log x) ^ 1 * x ^ (-(1 : ℝ)) -
            (Real.log x) ^ 0 * x ^ (-(1 : ℝ)))
        atTop (𝓝 1) := by
      simpa using (((tendsto_const_nhds.sub
        ((tendsto_log_pow_mul_rpow_neg_atTop 2 zero_lt_one).const_mul (1 / 2 : ℝ))).sub
        (tendsto_log_pow_mul_rpow_neg_atTop 1 zero_lt_one)).sub
        (tendsto_log_pow_mul_rpow_neg_atTop 0 zero_lt_one))
    refine h_poly.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx1
    have hx0 : 0 < x := lt_trans zero_lt_one hx1
    have hlog_pos : 0 < Real.log x := Real.log_pos hx1
    rw [fbmreMSD_apply, betaInterval_one_three_mgf (by norm_num)
      (mul_ne_zero two_ne_zero hlog_pos.ne')]
    have hexp_h1 : Real.exp ((2 * Real.log x) * (1 / 4 : ℝ)) = x ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_def_of_pos hx0]; congr 1; ring
    have hp3 : x ^ (3 / 2 : ℝ) = x ^ (1 / 2 : ℝ) * x := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hx0, Real.rpow_one]
    rw [show (2 * Real.log x) * (3 / 4 - 1 / 4 : ℝ) = Real.log x by ring, hexp_h1,
      Real.exp_log hx0, hp3, Real.rpow_neg hx0.le, Real.rpow_one, pow_zero, one_mul, pow_one]
    field_simp [hx0.ne', hlog_pos.ne', (Real.rpow_pos_of_pos hx0 (1 / 2)).ne']; ring
  have h_shift_pow (c : ℝ) :
      Tendsto (fun Δ : ℝ ↦ (Δ + c) ^ (3 / 2 : ℝ) / Δ ^ (3 / 2 : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun Δ : ℝ ↦ 1 + c * Δ⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul c)
    have h2 : Tendsto (fun Δ : ℝ ↦ (1 + c * Δ⁻¹) ^ (3 / 2 : ℝ)) atTop (𝓝 1) := by
      simpa [Function.comp_def] using
        (continuousAt_rpow_const 1 (3 / 2 : ℝ) (Or.inl one_ne_zero)).tendsto.comp h1
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (max 0 (-c))] with Δ hΔ
    have hΔ0 : 0 < Δ := lt_of_le_of_lt (le_max_left _ _) hΔ
    have hΔc : 0 < Δ + c := by linarith [lt_of_le_of_lt (le_max_right _ _) hΔ]
    rw [show 1 + c * Δ⁻¹ = (Δ + c) / Δ by field_simp [hΔ0.ne'], Real.div_rpow hΔc.le hΔ0.le]
  have h_shift_log (c : ℝ) :
      Tendsto (fun Δ : ℝ ↦ Real.log (Δ + c) / Real.log Δ) atTop (𝓝 1) := by
    have h1 : Tendsto (fun Δ : ℝ ↦ 1 + c * Δ⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul c)
    have hlog1 : Tendsto (fun Δ : ℝ ↦ Real.log (1 + c * Δ⁻¹)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    have hquo : Tendsto (fun Δ : ℝ ↦ 1 + Real.log (1 + c * Δ⁻¹) / Real.log Δ) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hlog1.div_atTop Real.tendsto_log_atTop)
    refine hquo.congr' ?_
    filter_upwards [eventually_gt_atTop (max 1 (-c))] with Δ hΔ
    have hΔ1 : 1 < Δ := lt_of_le_of_lt (le_max_left _ _) hΔ
    have hΔ0 : 0 < Δ := lt_trans zero_lt_one hΔ1
    have hΔc : 0 < Δ + c := by linarith [lt_of_le_of_lt (le_max_right _ _) hΔ]
    rw [show 1 + c * Δ⁻¹ = (Δ + c) / Δ by field_simp [hΔ0.ne'], Real.log_div hΔc.ne' hΔ0.ne']
    field_simp [(Real.log_pos hΔ1).ne']; ring
  have h_term (c : ℝ) :
      Tendsto (fun Δ : ℝ ↦ fbmreMSD μ (Δ + c) / (6 * Δ ^ (3 / 2 : ℝ) / Real.log Δ ^ 3))
        atTop (𝓝 1) := by
    have h_rat := ((h_msd_asymp.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := c)))).mul
      (h_shift_pow c)).div ((h_shift_log c).pow 3) (by norm_num)
    rw [one_mul, one_pow, div_one] at h_rat
    refine h_rat.congr' ?_
    filter_upwards [eventually_gt_atTop (max 1 (1 - c))] with Δ hΔ
    have hΔ1 : 1 < Δ := lt_of_le_of_lt (le_max_left _ _) hΔ
    have hΔ0 : 0 < Δ := lt_trans zero_lt_one hΔ1
    have hΔc1 : 1 < Δ + c := by linarith [lt_of_le_of_lt (le_max_right _ _) hΔ]
    simp only [Pi.div_apply, Function.comp_apply, id_eq]
    field_simp [(Real.log_pos hΔ1).ne', (Real.log_pos hΔc1).ne',
      (Real.rpow_pos_of_pos hΔ0 _).ne',
      (Real.rpow_pos_of_pos (lt_trans zero_lt_one hΔc1) _).ne']
  have h_const_zero : Tendsto
      (fun Δ : ℝ ↦ fbmreMSD μ 2 / (6 * Δ ^ (3 / 2 : ℝ) / Real.log Δ ^ 3)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun Δ : ℝ ↦ (fbmreMSD μ 2 / 6) * ((Real.log Δ) ^ 3 * Δ ^ (-(3 / 2 : ℝ))))
        atTop (𝓝 0) := by
      simpa using (tendsto_log_pow_mul_rpow_neg_atTop 3 (by norm_num : (0 : ℝ) < 3 / 2)).const_mul
        (fbmreMSD μ 2 / 6)
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with Δ hΔ1
    have hΔ0 : 0 < Δ := lt_trans zero_lt_one hΔ1
    rw [Real.rpow_neg hΔ0.le]
    field_simp [(Real.rpow_pos_of_pos hΔ0 _).ne', (Real.log_pos hΔ1).ne']
  have h_acvf_lead : Tendsto
      (fun Δ : ℝ ↦ fbmreACVF μ 2 Δ / (6 * Δ ^ (3 / 2 : ℝ) / Real.log Δ ^ 3)) atTop (𝓝 1) := by
    have hcomb := (((h_term 2).add (h_term (-2))).mul_const (1 / 2 : ℝ)).sub h_const_zero
    rw [show ((1 : ℝ) + 1) * (1 / 2 : ℝ) - 0 = 1 by norm_num] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (3 : ℝ)] with Δ hΔ3
    have heq := fbmreACVF_eq_half_msd_of_ae_mem_Icc hsupp (by norm_num : (0 : ℝ) < 2)
      (by linarith) (by linarith)
    rw [heq, abs_of_neg (by linarith : 2 - Δ < 0), neg_sub, add_comm 2 Δ, ← sub_eq_add_neg]; ring
  have h_corr_lim : Tendsto
      (fun Δ : ℝ ↦ 1 - (2 / Δ) ^ (3 / 2 : ℝ) * (Real.log Δ ^ 3 / Real.log 2 ^ 3))
      atTop (𝓝 1) := by
    have h0 := (tendsto_log_pow_mul_rpow_neg_atTop 3 (by norm_num : (0 : ℝ) < 3 / 2)).const_mul
      ((2 : ℝ) ^ (3 / 2 : ℝ) / Real.log 2 ^ 3)
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    rw [mul_zero, sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with Δ hΔ1
    have hΔ0 : 0 < Δ := lt_trans zero_lt_one hΔ1
    rw [Real.div_rpow (by norm_num) hΔ0.le, Real.rpow_neg hΔ0.le]; ring
  have h_true_lim : Tendsto
      (fun Δ : ℝ ↦ fbmreACVF μ 2 Δ / trueBetaLargeStepACVF (1 / 4) (3 / 4) 1 3 2 Δ)
      atTop (𝓝 1) := by
    have hq := h_acvf_lead.div h_corr_lim one_ne_zero; rw [div_one] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with Δ hΔ1
    dsimp [Pi.div_apply, trueBetaLargeStepACVF]
    rw [hG4, hG1, show 2 * (3 / 4 - 1 / 4 : ℝ) = 1 by norm_num,
      show 2 * (3 / 4 : ℝ) = 3 / 2 by norm_num]
    field_simp [(Real.rpow_pos_of_pos (lt_trans zero_lt_one hΔ1) _).ne', (Real.log_pos hΔ1).ne']
    rw [Real.one_rpow, mul_one, mul_comm (Real.log Δ ^ 3) ((2 / Δ) ^ (3 / 2 : ℝ))]; norm_num
  have h_paper_lim : Tendsto
      (fun Δ : ℝ ↦ fbmreACVF μ 2 Δ / paperBetaLargeStepACVF (1 / 4) (3 / 4) 1 3 2 Δ)
      atTop (𝓝 2) := by
    have hm := h_true_lim.mul_const (2 : ℝ); rw [one_mul] at hm
    refine hm.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with Δ _
    dsimp [trueBetaLargeStepACVF, paperBetaLargeStepACVF]
    rw [hG4, hG3, hG1, show 2 * (3 / 4 - 1 / 4 : ℝ) = 1 by norm_num,
      show 2 * (3 / 4 : ℝ) = 3 / 2 by norm_num]
    norm_num [← div_div]; ring
  exact ⟨hG3, hG1, h_true_lim, h_paper_lim, by norm_num⟩

/-- **Note 6a algebraic identity (Appendix D `\label{beta_app3}`, ll. 983–984)**: expanding
`h(2h - 1)` for `h = H₁ + (H₂ - H₁) u` yields `(H₂ - H₁)(4 H₁ - 1) u + 2 (H₂ - H₁)^2 u^2`,
whereas `\label{beta_app3}` drops the factor `2` in both `4 H₁` (printed `2 H₁`) and
`2 (H₂ - H₁)^2` (printed `(H₂ - H₁)^2`). -/
theorem erratum_beta_app3_poly_identity (H₁ H₂ u : ℝ) :
    (H₁ + (H₂ - H₁) * u) * (2 * (H₁ + (H₂ - H₁) * u) - 1) =
      H₁ * (2 * H₁ - 1) + (H₂ - H₁) * (4 * H₁ - 1) * u + 2 * (H₂ - H₁) ^ 2 * u ^ 2 := by
  ring

/-- Long-lag (`τ / Δ ≫ 1`) ACVF asymptotic formula printed in Appendix D `\label{beta_app3}`
(ll. 983–984), missing a factor of `2` in `(4 H₁ - 1)` and in `2 (H₂ - H₁)^2`. -/
@[expose]
noncomputable def paperBetaLongLagACVF (H₁ H₂ α β τ Δ : ℝ) : ℝ :=
  Δ ^ 2 / τ ^ (2 - 2 * H₁) *
    (H₁ * (2 * H₁ - 1) * Real.kummerM α (α + β) (2 * (H₂ - H₁) * Real.log τ) +
      (H₂ - H₁) * (2 * H₁ - 1) * α / (α + β) *
        Real.kummerM (α + 1) (α + β + 1) (2 * (H₂ - H₁) * Real.log τ) +
      (H₂ - H₁) ^ 2 * α * (α + 1) / ((α + β) * (α + β + 1)) *
        Real.kummerM (α + 2) (α + β + 2) (2 * (H₂ - H₁) * Real.log τ))

/-- Corrected long-lag (`τ / Δ ≫ 1`) ACVF asymptotic formula for the Beta distribution on
`[H₁, H₂]`. -/
@[expose]
noncomputable def trueBetaLongLagACVF (H₁ H₂ α β τ Δ : ℝ) : ℝ :=
  Δ ^ 2 / τ ^ (2 - 2 * H₁) *
    (H₁ * (2 * H₁ - 1) * Real.kummerM α (α + β) (2 * (H₂ - H₁) * Real.log τ) +
      (H₂ - H₁) * (4 * H₁ - 1) * α / (α + β) *
        Real.kummerM (α + 1) (α + β + 1) (2 * (H₂ - H₁) * Real.log τ) +
      2 * (H₂ - H₁) ^ 2 * α * (α + 1) / ((α + β) * (α + β + 1)) *
        Real.kummerM (α + 2) (α + β + 2) (2 * (H₂ - H₁) * Real.log τ))

/-- **Note 6b counterexample (Appendix D `\label{beta_app3}`, ll. 983–984)**: at `H₁ = 1 / 4`,
`H₂ = 3 / 4`, `α = 1`, `β = 1`, for every `τ > 0` and `Δ > 0` (and in particular at `τ = 2,
Δ = 1`), the paper's `\label{beta_app3}` RHS is strictly smaller than the true asymptotic RHS. -/
theorem erratum_beta_app3_counterexample {τ Δ : ℝ} (hτ : 0 < τ) (hΔ : 0 < Δ) :
    paperBetaLongLagACVF (1 / 4) (3 / 4) 1 1 τ Δ <
        trueBetaLongLagACVF (1 / 4) (3 / 4) 1 1 τ Δ ∧
      paperBetaLongLagACVF (1 / 4) (3 / 4) 1 1 τ Δ ≠
        trueBetaLongLagACVF (1 / 4) (3 / 4) 1 1 τ Δ := by
  have hG1 : Real.Gamma 1 = 1 := Real.Gamma_one
  have hG2 : Real.Gamma 2 = 1 := Real.Gamma_two
  have hG3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG2]; norm_num
  have hG4 : Real.Gamma 4 = 6 := by
    rw [show (4 : ℝ) = 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG3]; norm_num
  set z : ℝ := Real.log τ
  have hk23 : Real.kummerM (1 + 1) (1 + 1 + 1) z =
      2 * ∫ u in (0 : ℝ)..1, Real.exp (z * u) * u := by
    have he := Real.kummerM_eq_euler_integral (a := 2) (b := 3) (by norm_num) (by norm_num) z
    rw [show (1 + 1 : ℝ) = 2 by norm_num, show (2 + 1 : ℝ) = 3 by norm_num, he, hG3, hG2,
      show (3 - 2 : ℝ) = 1 by norm_num, hG1]
    norm_num
  have hk34 : Real.kummerM (1 + 2) (1 + 1 + 2) z =
      3 * ∫ u in (0 : ℝ)..1, Real.exp (z * u) * u ^ 2 := by
    have he := Real.kummerM_eq_euler_integral (a := 3) (b := 4) (by norm_num) (by norm_num) z
    rw [show (1 + 2 : ℝ) = 3 by norm_num, show (1 + 1 + 2 : ℝ) = 4 by norm_num, he, hG4, hG3,
      show (4 - 3 : ℝ) = 1 by norm_num, hG1]
    norm_num [Real.rpow_two]
  have hc1 : Continuous (fun u : ℝ ↦ Real.exp (z * u) * u) :=
    ((continuous_const.mul continuous_id).rexp).mul continuous_id
  have hc2 : Continuous (fun u : ℝ ↦ Real.exp (z * u) * u ^ 2) :=
    ((continuous_const.mul continuous_id).rexp).mul (continuous_id.pow 2)
  have h_diff : trueBetaLongLagACVF (1 / 4) (3 / 4) 1 1 τ Δ -
      paperBetaLongLagACVF (1 / 4) (3 / 4) 1 1 τ Δ =
      (Δ ^ 2 / τ ^ (2 - 2 * (1 / 4 : ℝ))) *
        ((1 / 4 : ℝ) * ∫ u in (0 : ℝ)..1, Real.exp (z * u) * (u + u ^ 2)) := by
    dsimp [trueBetaLongLagACVF, paperBetaLongLagACVF]
    have hz_eq : 2 * (3 / 4 - 1 / 4 : ℝ) * Real.log τ = z := by dsimp [z]; ring
    rw [hz_eq, hk23, hk34]
    have h_integrand : ∫ u in (0 : ℝ)..1, Real.exp (z * u) * (u + u ^ 2) =
        (∫ u in (0 : ℝ)..1, Real.exp (z * u) * u) +
          ∫ u in (0 : ℝ)..1, Real.exp (z * u) * u ^ 2 := by
      rw [← intervalIntegral.integral_add hc1.continuousOn.intervalIntegrable
        hc2.continuousOn.intervalIntegrable]
      refine intervalIntegral.integral_congr fun u _ ↦ by ring
    rw [h_integrand]; ring
  have h_int_pos : 0 < ∫ u in (0 : ℝ)..1, Real.exp (z * u) * (u + u ^ 2) := by
    refine intervalIntegral.integral_pos zero_lt_one
      (((continuous_const.mul continuous_id).rexp).mul
        (continuous_id.add (continuous_id.pow 2))).continuousOn
      (fun u hu ↦ mul_nonneg (Real.exp_pos _).le (by nlinarith [hu.1]))
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by positivity⟩
  have h_fac_pos : 0 < Δ ^ 2 / τ ^ (2 - 2 * (1 / 4 : ℝ)) :=
    div_pos (sq_pos_of_pos hΔ) (Real.rpow_pos_of_pos hτ _)
  have h_pos : 0 < trueBetaLongLagACVF (1 / 4) (3 / 4) 1 1 τ Δ -
      paperBetaLongLagACVF (1 / 4) (3 / 4) 1 1 τ Δ := by
    rw [h_diff]; positivity
  exact ⟨sub_pos.mp h_pos, ne_of_lt (sub_pos.mp h_pos)⟩

/-- **Note 6c asymptotic counterexample (Appendix D `\label{beta_app3}`, ll. 983–984)**: at
`H₁ = 1 / 4`, `H₂ = 3 / 4`, `α = 1`, `β = 1`, for every `Δ > 0`, as `τ → ∞` the ratio of the
true ACVF to `trueBetaLongLagACVF` tends to `1`, whereas the ratio to the paper's
`\label{beta_app3}` formula `paperBetaLongLagACVF` tends to `-3 ≠ 1` (wrong sign and wrong
magnitude). -/
theorem erratum_beta_app3_asymp_counterexample {Δ : ℝ} (hΔ : 0 < Δ) :
    Tendsto (fun τ : ℝ ↦ fbmreACVF (betaIntervalHurstMeasure (1 / 4) (3 / 4) 1 1) τ Δ /
        trueBetaLongLagACVF (1 / 4) (3 / 4) 1 1 τ Δ) atTop (𝓝 1) ∧
      Tendsto (fun τ : ℝ ↦ fbmreACVF (betaIntervalHurstMeasure (1 / 4) (3 / 4) 1 1) τ Δ /
        paperBetaLongLagACVF (1 / 4) (3 / 4) 1 1 τ Δ) atTop (𝓝 (-3)) ∧
      (-3 : ℝ) ≠ 1 := by
  let L : ℝ → ℝ := fun τ ↦ Δ ^ 2 * τ ^ (-(1 / 2 : ℝ)) / Real.log τ
  have hL_ne (τ : ℝ) (hτ1 : 1 < τ) : L τ ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero 2 hΔ.ne')
      (Real.rpow_pos_of_pos (zero_lt_one.trans hτ1) _).ne') (Real.log_pos hτ1).ne'
  have h_acvf : Tendsto (fun τ : ℝ ↦
      fbmreACVF (betaIntervalHurstMeasure (1 / 4) (3 / 4) 1 1) τ Δ / L τ) atTop (𝓝 (3 / 8 : ℝ))
        := by
    have hu := (uniformHurstMeasure_fbmreACVF_tendsto_atTop (H₁ := 1 / 4) (H₂ := 3 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hΔ).const_mul (3 / 8 : ℝ)
    rw [mul_one] at hu
    refine hu.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with τ hτ1
    rw [betaIntervalHurstMeasure_one_one_eq_uniform (by norm_num),
      show 2 * ((3 / 4 : ℝ) - 1) = -(1 / 2 : ℝ) by norm_num]
    dsimp only [L]
    have h1 := (Real.log_pos hτ1).ne'
    have h2 := (Real.rpow_pos_of_pos (zero_lt_one.trans hτ1) (-(1 / 2 : ℝ))).ne'
    field_simp [hΔ.ne', h1, h2]
    ring
  have hkum (a : ℝ) (ha : 0 < a) : Tendsto
      (fun τ : ℝ ↦ Real.kummerM a (a + 1) (Real.log τ) / (τ / Real.log τ)) atTop (𝓝 a) := by
    have hk := ((kummerM_tendsto_atTop ha (by linarith : a < a + 1)).comp
      Real.tendsto_log_atTop).const_mul a
    rw [mul_one] at hk
    refine hk.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with τ hτ1
    have hτ0 : 0 < τ := zero_lt_one.trans hτ1
    dsimp only [Function.comp_def]
    rw [Real.Gamma_add_one ha.ne', Real.exp_log hτ0,
      show a - (a + 1) = (-1 : ℝ) by ring, Real.rpow_neg_one]
    field_simp [ha.ne', (Real.Gamma_pos_of_pos ha).ne', hτ0.ne', (Real.log_pos hτ1).ne']
  have hpow_fac (τ : ℝ) (hτ1 : 1 < τ) :
      Δ ^ 2 / τ ^ (2 - 2 * (1 / 4 : ℝ)) * (τ / Real.log τ) = L τ := by
    have hτ0 : 0 < τ := zero_lt_one.trans hτ1
    dsimp only [L]
    rw [show 2 - 2 * (1 / 4 : ℝ) = (3 / 2 : ℝ) by norm_num,
      show -(1 / 2 : ℝ) = 1 - (3 / 2 : ℝ) by norm_num, Real.rpow_sub hτ0, Real.rpow_one]
    field_simp [(Real.log_pos hτ1).ne', (Real.rpow_pos_of_pos hτ0 _).ne']
  have h_true : Tendsto (fun τ : ℝ ↦ trueBetaLongLagACVF (1 / 4) (3 / 4) 1 1 τ Δ / L τ)
      atTop (𝓝 (3 / 8 : ℝ)) := by
    have hcomb := ((hkum 1 one_pos).const_mul (-(1 / 8 : ℝ))).add
      ((hkum 3 (by norm_num)).const_mul (1 / 6 : ℝ))
    rw [show -(1 / 8 : ℝ) * 1 + (1 / 6 : ℝ) * 3 = 3 / 8 by norm_num] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with τ hτ1
    dsimp only [trueBetaLongLagACVF]
    rw [show 2 * (3 / 4 - 1 / 4 : ℝ) * Real.log τ = Real.log τ by ring,
      show (1 + 1 : ℝ) = 2 by norm_num, show (2 + 1 : ℝ) = 3 by norm_num,
      show (1 + 2 : ℝ) = 3 by norm_num, show (2 + 2 : ℝ) = 4 by norm_num,
      show (3 + 1 : ℝ) = 4 by norm_num, ← hpow_fac τ hτ1]
    have hτ0 : 0 < τ := zero_lt_one.trans hτ1
    have h1 := (Real.log_pos hτ1).ne'
    have h2 := (Real.rpow_pos_of_pos hτ0 (2 - 2 * (1 / 4 : ℝ))).ne'
    field_simp [hΔ.ne', hτ0.ne', h1, h2]
    ring
  have h_paper : Tendsto (fun τ : ℝ ↦ paperBetaLongLagACVF (1 / 4) (3 / 4) 1 1 τ Δ / L τ)
      atTop (𝓝 (-(1 / 8 : ℝ))) := by
    have hcomb := (((hkum 1 one_pos).const_mul (-(1 / 8 : ℝ))).add
      ((hkum 2 two_pos).const_mul (-(1 / 8 : ℝ)))).add
      ((hkum 3 (by norm_num)).const_mul (1 / 12 : ℝ))
    rw [show -(1 / 8 : ℝ) * 1 + -(1 / 8 : ℝ) * 2 + (1 / 12 : ℝ) * 3 = -(1 / 8 : ℝ) by norm_num]
      at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with τ hτ1
    dsimp only [paperBetaLongLagACVF]
    rw [show 2 * (3 / 4 - 1 / 4 : ℝ) * Real.log τ = Real.log τ by ring,
      show (1 + 1 : ℝ) = 2 by norm_num, show (2 + 1 : ℝ) = 3 by norm_num,
      show (1 + 2 : ℝ) = 3 by norm_num, show (2 + 2 : ℝ) = 4 by norm_num,
      show (3 + 1 : ℝ) = 4 by norm_num, ← hpow_fac τ hτ1]
    have hτ0 : 0 < τ := zero_lt_one.trans hτ1
    have h1 := (Real.log_pos hτ1).ne'
    have h2 := (Real.rpow_pos_of_pos hτ0 (2 - 2 * (1 / 4 : ℝ))).ne'
    field_simp [hΔ.ne', hτ0.ne', h1, h2]
    ring
  refine ⟨?_, ?_, by norm_num⟩
  · have hq := h_acvf.div h_true (by norm_num)
    rw [div_self (by norm_num)] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with τ hτ1
    exact div_div_div_cancel_right₀ (hL_ne τ hτ1) _ _
  · have hq := h_acvf.div h_paper (by norm_num)
    rw [show (3 / 8 : ℝ) / -(1 / 8 : ℝ) = -3 by norm_num] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with τ hτ1
    exact div_div_div_cancel_right₀ (hL_ne τ hτ1) _ _

end Papers.arxiv_2206_03818

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Shi, Shaodan Ma, Guanghua Yang, Kam
   Weng Tam, Ming-Hua Xia, "A General Analytical Approach for Outage Analysis of HARQ-IR over
   Correlated Fading Channels", arXiv:2209.12975 (v1), https://arxiv.org/abs/2209.12975.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_12975.ChannelLaw
public import Papers.arxiv_2209_12975.ShiftedGammaProduct
public import TauCeti.Probability.Distributions.Nakagami.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Exact Outage Analysis for HARQ-IR over Correlated Rayleigh Fading Channels

Formalizes Section III of the source paper on the correlated Rayleigh channel carriers from
`SystemModel`, `ChannelLaw`, and `ShiftedGammaProduct`:

1. **Conditional SNR PDF (`\label{eqn:cond_pdf_r_k_rew}`, Eq. (7))**: rescaled degree-`2` noncentral
   chi-squared bridge and nonnegativity.
2. **Tricomi `Ψ`, Conditional Mellin Transform (`\label{eqn_mellin_Rk1}`, Eq. (8)), & Conditional
   PDF (`\label{eqn_pdf_G_on_T}`, Eq. (10))**: `harqTricomiPsi`,
   `harqConditionalMellinTransform`, `harqConditionalProductGainPDF`,
   `harqProductGain_cond_eq_withDensity`, and the conditional Mellin transform identities for all
   `s : ℝ` (bypassing Eq. (9) contour inversion directly via Eq. (10) pushforward density for all
   `K ≥ 1`).
3. **Shared Fading Marginalization (`\label{eqn:f_G_PDF}`, Eq. (12)) & Theorem 1
   (`\label{the:cdf_pdf_corr_gam_shif}`, Eqs. (14)–(15))**: `harqProductGainPDF`, Theorem 1
   (`harqProductGainPDF_eq_tsum`
   and negative-multinomial expectation form), `harqProductGainMeasure_eq_withDensity`, and
   `integrable_harqProductGainPDF`.
4. **Corollary 1 (`\label{eqn:CDF_G_def_sec}`, Eqs. (16)–(17)), Eq. (18), Zero-Correlation
Reduction, & Remark 1 (`\label{remark}`, Eq. (19))**: CDF-from-PDF integral, mixture expansions,
   `ρ = 0` reduction, and Nakagami-`m` equivalence.

## Formalization notes

The Mellin-Barnes contour inversion in Eq. (9) is bypassed: for all
`K ≥ 1`, `harqProductGain_cond_eq_withDensity` proves the conditional product-gain density Eq.
(10) directly via pushforward measures, and
`integral_rpow_productGain_cond_eq_harqConditionalMellinTransform` and
`integral_rpow_harqConditionalProductGainPDF_eq_harqConditionalMellinTransform` establish the
conditional Mellin transform Eq. (8) for all `s : ℝ`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2209_12975

variable {K : ℕ} {P σ : Fin K → ℝ} {ρ : ℝ} {δ : ℕ}

/-! ### Conditional SNR PDF and Noncentral Chi-Squared Bridge -/

/-- Conditioned on `T = |α₀|² ≥ 0`, `harqConditionalSNRPDF` at `x > 0` coincides with the rescaled
degree-`2` noncentral chi-squared density with scale `harqScale P σ ρ δ k / 2`. -/
theorem harqConditionalSNRPDF_eq_noncentralChiSquaredPDFReal {k : Fin K} (hP : 0 < P k)
    (hσ : σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ) {T : ℝ} (hT : 0 ≤ T) {x : ℝ} (hx : 0 < x) :
    harqConditionalSNRPDF P σ ρ δ k T x = 2 / harqScale P σ ρ δ k *
      TauCeti.Probability.noncentralChiSquaredPDFReal 2
        (Real.toNNReal (2 * harqWeightRatio ρ δ k * T)) (2 * x / harqScale P σ ρ δ k) := by
  have hΩ := harqScale_pos hP hσ hρ hδ; have hq := harqWeightRatio_nonneg hρ hδ k
  have h2x : 0 < 2 * x / harqScale P σ ρ δ k := by positivity
  rw [harqConditionalSNRPDF_eq_poisson_gamma_tsum hP hσ hρ hδ T hx.le,
    TauCeti.Probability.noncentralChiSquaredPDFReal_of_pos (by norm_num : (0 : ℝ) ≤ 2) h2x,
    ← tsum_mul_left]
  congr 1; ext l
  rw [poissonMeasure_real_singleton, TauCeti.Probability.chiSquaredPDFReal_eq_gammaPDFReal,
    show ((Real.toNNReal (2 * harqWeightRatio ρ δ k * T) / 2 : ℝ≥0) : ℝ) =
        harqWeightRatio ρ δ k * T by
      rw [NNReal.coe_div, NNReal.coe_ofNat, Real.coe_toNNReal _ (by positivity)]; ring,
    show (1 : ℝ) + (l : ℝ) = ((l + 1 : ℕ) : ℝ) by push_cast; ring,
    show (2 + 2 * (l : ℝ)) / 2 = ((l + 1 : ℕ) : ℝ) by push_cast; ring,
    TauCeti.Probability.gammaPDFReal_nat_eq (k := l + 1) (by omega) hx.le,
    TauCeti.Probability.gammaPDFReal_nat_eq (k := l + 1) (by omega) h2x.le, Nat.add_sub_cancel,
    show -((1 / 2 : ℝ) * (2 * x / harqScale P σ ρ δ k)) = -((harqScale P σ ρ δ k)⁻¹ * x) by
      field_simp [hΩ.ne'],
    show (2 * x / harqScale P σ ρ δ k) ^ l = 2 ^ l * (x / harqScale P σ ρ δ k) ^ l by
      rw [mul_div_assoc, mul_pow], pow_succ, pow_succ]
  have hhalf : (1 / 2 : ℝ) ^ l * 2 ^ l = 1 := by rw [← mul_pow]; norm_num
  have hfac : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  field_simp [hΩ.ne', hfac]
  rw [mul_assoc ((harqWeightRatio ρ δ k * T) ^ l) ((1 / 2 : ℝ) ^ l) (2 ^ l), hhalf, mul_one]
  simp only [div_eq_mul_inv, mul_pow, one_mul]; ring

/-- `harqConditionalSNRPDF` is nonnegative everywhere for `0 ≤ T`. -/
theorem harqConditionalSNRPDF_nonneg {k : Fin K} (hP : 0 < P k) (hσ : σ k ≠ 0) (hρ : |ρ| < 1)
    (hδ : 1 ≤ δ) {T : ℝ} (hT : 0 ≤ T) (x : ℝ) : 0 ≤ harqConditionalSNRPDF P σ ρ δ k T x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [harqConditionalSNRPDF_eq_poisson_gamma_tsum hP hσ hρ hδ T hx]
    refine tsum_nonneg fun l ↦ ?_
    have hΩ := harqScale_pos hP hσ hρ hδ; have hq := harqWeightRatio_nonneg hρ hδ k
    exact mul_nonneg (by positivity) (gammaPDFReal_nonneg (by positivity) (inv_pos.mpr hΩ) x)
  · rw [harqConditionalSNRPDF_of_neg P σ ρ δ k T hx]

/-! ### Tricomi `Ψ`, Conditional Mellin Transform, and Conditional Product-Gain PDF -/

/-- Tricomi's confluent hypergeometric function `Ψ(1 + l, 1 + l + s; z)` on `(0, ∞)`. -/
def harqTricomiPsi (l : ℕ) (s z : ℝ) : ℝ :=
  (Real.Gamma (1 + (l : ℝ)))⁻¹ * ∫ u in Ioi 0, Real.exp (-(z * u)) * u ^ l * (1 + u) ^ (s - 1)

/-- Unfolds `harqTricomiPsi`. -/
theorem harqTricomiPsi_def (l : ℕ) (s z : ℝ) : harqTricomiPsi l s z =
    (Real.Gamma (1 + (l : ℝ)))⁻¹ *
      ∫ u in Ioi 0, Real.exp (-(z * u)) * u ^ l * (1 + u) ^ (s - 1) := by rfl

/-- Mellin integral of `(1 + u) ^ (s - 1)` against `gammaPDFReal (1 + l) Ω⁻¹`. -/
theorem integral_rpow_one_add_gammaPDFReal_eq_harqTricomiPsi (Ω : ℝ) (l : ℕ) (s : ℝ) :
    ∫ u in Ioi 0, gammaPDFReal (1 + (l : ℝ)) Ω⁻¹ u * (1 + u) ^ (s - 1) =
      Ω⁻¹ ^ (1 + l) * harqTricomiPsi l s Ω⁻¹ := by
  have hcongr : ∀ u ∈ Ioi (0 : ℝ), gammaPDFReal (1 + (l : ℝ)) Ω⁻¹ u * (1 + u) ^ (s - 1) =
      (Ω⁻¹ ^ (1 + l) * (Real.Gamma (1 + (l : ℝ)))⁻¹) *
        (Real.exp (-(Ω⁻¹ * u)) * u ^ l * (1 + u) ^ (s - 1)) := fun u hu ↦ by
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg (le_of_lt hu),
      show (1 : ℝ) + (l : ℝ) - 1 = (l : ℝ) by ring, Real.rpow_natCast,
      show (1 : ℝ) + (l : ℝ) = ((1 + l : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
      show ((1 + l : ℕ) : ℝ) = 1 + (l : ℝ) by push_cast; ring]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, harqTricomiPsi_def,
    mul_assoc]

/-- Expectation `E[(1 + U) ^ (s - 1)]` for `U ~ Gamma(1 + l, Ω⁻¹)`. -/
theorem integral_one_add_rpow_gammaMeasure_eq_harqTricomiPsi {Ω : ℝ} (hΩ : 0 < Ω) (l : ℕ)
    (s : ℝ) : ∫ u : ℝ, (1 + u) ^ (s - 1) ∂(gammaMeasure (1 + (l : ℝ)) Ω⁻¹) =
      Ω⁻¹ ^ (1 + l) * harqTricomiPsi l s Ω⁻¹ := by
  rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_gammaPDFReal (1 + (l : ℝ)) Ω⁻¹).aemeasurable
      (ae_of_all _ (gammaPDFReal_nonneg (by positivity) (inv_pos.mpr hΩ)))]
  simp_rw [smul_eq_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ici (0 : ℝ)) (fun u hu ↦ by
        rw [mem_Ici] at hu; rw [gammaPDFReal, ite_eq_right hu, zero_mul]),
    integral_Ici_eq_integral_Ioi]
  exact integral_rpow_one_add_gammaPDFReal_eq_harqTricomiPsi Ω l s

/-- Conditional Mellin transform `ϕ(s | t) = E[G ^ (s - 1) | T = t]` (Eq. (8)). -/
def harqConditionalMellinTransform (P σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (t s : ℝ) : ℝ :=
  ∑' l : Fin K → ℕ, t ^ (∑ k : Fin K, l k) * Real.exp (-t * ∑ k : Fin K, harqWeightRatio ρ δ k) *
    ∏ k : Fin K, ((harqWeightRatio ρ δ k ^ l k /
        (((l k).factorial : ℝ) * (harqScale P σ ρ δ k) ^ (1 + l k))) *
      harqTricomiPsi (l k) s (harqScale P σ ρ δ k)⁻¹)

/-- Unfolds `harqConditionalMellinTransform`. -/
theorem harqConditionalMellinTransform_def (P σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (t s : ℝ) :
    harqConditionalMellinTransform P σ ρ δ t s = ∑' l : Fin K → ℕ,
      t ^ (∑ k : Fin K, l k) * Real.exp (-t * ∑ k : Fin K, harqWeightRatio ρ δ k) *
        ∏ k : Fin K, ((harqWeightRatio ρ δ k ^ l k /
            (((l k).factorial : ℝ) * (harqScale P σ ρ δ k) ^ (1 + l k))) *
          harqTricomiPsi (l k) s (harqScale P σ ρ δ k)⁻¹) := by rfl

/-- Conditional product-gain PDF `f_{G | T}(x | t)` (Eq. (10)). -/
def harqConditionalProductGainPDF (P σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (t x : ℝ) : ℝ :=
  ∑' l : Fin K → ℕ, harqCondWeight ρ δ t l * harqShiftedGammaProdPDF (harqScale P σ ρ δ) l x

/-- Unfolds `harqConditionalProductGainPDF`. -/
theorem harqConditionalProductGainPDF_def (P σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (t x : ℝ) :
    harqConditionalProductGainPDF P σ ρ δ t x = ∑' l : Fin K → ℕ,
      harqCondWeight ρ δ t l * harqShiftedGammaProdPDF (harqScale P σ ρ δ) l x := by rfl

private theorem summable_harqCondWeight_mul_harqShiftedGammaProdPDF (hK : 1 ≤ K) (hP : ∀ k, 0 < P k)
    (hσ : ∀ k, σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    Summable fun l : Fin K → ℕ ↦
      harqCondWeight ρ δ t l * harqShiftedGammaProdPDF (harqScale P σ ρ δ) l x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hK
  have hΩ : ∀ k, 0 < harqScale P σ ρ δ k := fun k ↦ harqScale_pos (hP k) (hσ k) hρ hδ
  exact Summable.of_nonneg_of_le
    (fun l ↦ mul_nonneg (harqCondWeight_nonneg hρ hδ ht l) (harqShiftedGammaProdPDF_nonneg hΩ l x))
    (fun l ↦ mul_le_mul_of_nonneg_left (harqShiftedGammaProdPDF_le_inv_scale hΩ l x)
      (harqCondWeight_nonneg hρ hδ ht l)) ((summable_harqCondWeight ρ δ t).mul_right _)

/-- `harqConditionalProductGainPDF` is nonnegative everywhere for `0 ≤ t`. -/
theorem harqConditionalProductGainPDF_nonneg (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (hρ : |ρ| < 1)
    (hδ : 1 ≤ δ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : 0 ≤ harqConditionalProductGainPDF P σ ρ δ t x := by
  rw [harqConditionalProductGainPDF_def]
  exact tsum_nonneg fun l ↦ mul_nonneg (harqCondWeight_nonneg hρ hδ ht l)
    (harqShiftedGammaProdPDF_nonneg (fun k ↦ harqScale_pos (hP k) (hσ k) hρ hδ) l x)

/-- `harqConditionalProductGainPDF` vanishes for `x < 1`. -/
theorem harqConditionalProductGainPDF_of_lt_one (P σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (t : ℝ)
    {x : ℝ} (hx : x < 1) : harqConditionalProductGainPDF P σ ρ δ t x = 0 := by
  rw [harqConditionalProductGainPDF_def]
  simp_rw [harqShiftedGammaProdPDF_of_lt_one _ _ hx, mul_zero]; exact tsum_zero

/-- Uniform upper bound `harqConditionalProductGainPDF P σ ρ δ t x ≤ (harqScale P σ ρ δ ⟨0, hK⟩)⁻¹`
for `1 ≤ K` and `0 ≤ t`. -/
theorem harqConditionalProductGainPDF_le_inv_scale (hK : 1 ≤ K) (hP : ∀ k, 0 < P k)
    (hσ : ∀ k, σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    harqConditionalProductGainPDF P σ ρ δ t x ≤ (harqScale P σ ρ δ ⟨0, hK⟩)⁻¹ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hK
  have hΩ : ∀ k, 0 < harqScale P σ ρ δ k := fun k ↦ harqScale_pos (hP k) (hσ k) hρ hδ
  rw [harqConditionalProductGainPDF_def]
  have hle := (summable_harqCondWeight_mul_harqShiftedGammaProdPDF (Nat.succ_pos m) hP hσ hρ hδ ht
    x).tsum_le_tsum (fun l ↦ mul_le_mul_of_nonneg_left (harqShiftedGammaProdPDF_le_inv_scale hΩ l x)
      (harqCondWeight_nonneg hρ hδ ht l)) ((summable_harqCondWeight ρ δ t).mul_right _)
  rwa [tsum_mul_right, tsum_harqCondWeight, one_mul] at hle

private theorem measurable_harqCondWeight (ρ : ℝ) (δ : ℕ) (l : Fin K → ℕ) :
    Measurable fun t : ℝ ↦ harqCondWeight ρ δ t l := by
  rw [show (fun t : ℝ ↦ harqCondWeight ρ δ t l) =
      fun t ↦ t ^ (∑ k : Fin K, l k) * Real.exp (-t * ∑ k : Fin K, harqWeightRatio ρ δ k) *
        ∏ k : Fin K, (harqWeightRatio ρ δ k ^ l k / ((l k).factorial : ℝ)) from
    funext fun t ↦ harqCondWeight_def ρ δ t l]; fun_prop

/-- `harqConditionalProductGainPDF` is jointly measurable in `(t, x)`. -/
@[fun_prop] theorem measurable_uncurry_harqConditionalProductGainPDF (P σ : Fin K → ℝ) (ρ : ℝ)
    (δ : ℕ) : Measurable fun p : ℝ × ℝ ↦ harqConditionalProductGainPDF P σ ρ δ p.1 p.2 := by
  rw [show (fun p : ℝ × ℝ ↦ harqConditionalProductGainPDF P σ ρ δ p.1 p.2) = fun p ↦
      ∑' l : Fin K → ℕ, harqCondWeight ρ δ p.1 l * harqShiftedGammaProdPDF (harqScale P σ ρ δ) l p.2
    from funext fun p ↦ harqConditionalProductGainPDF_def P σ ρ δ p.1 p.2]
  exact Measurable.tsum fun l ↦ ((measurable_harqCondWeight ρ δ l).comp measurable_fst).mul
    ((measurable_harqShiftedGammaProdPDF _ l).comp measurable_snd)

/-- For fixed `t : ℝ`, `harqConditionalProductGainPDF P σ ρ δ t` is measurable in `x`. -/
@[fun_prop] theorem measurable_harqConditionalProductGainPDF (P σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ)
    (t : ℝ) : Measurable (harqConditionalProductGainPDF P σ ρ δ t) :=
  (measurable_uncurry_harqConditionalProductGainPDF P σ ρ δ).comp
    (measurable_const.prodMk measurable_id)

/-- Conditioned on `α₀ : ℂ`, for `1 ≤ K`, the conditional law of `G = ∏ k, (1 + γ_k)` has Lebesgue
density `harqConditionalProductGainPDF P σ ρ δ |α₀|²`. -/
theorem harqProductGain_cond_eq_withDensity (hK : 1 ≤ K) (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0)
    (hρ : |ρ| < 1) (hδ : 1 ≤ δ) (α₀ : ℂ) :
    (Measure.pi fun _ : Fin K ↦ TauCeti.Probability.properComplexGaussianScalar).map
        (fun α ↦ harqProductGain (harqSNR P σ ρ δ α₀ α)) = volume.withDensity
      (fun x ↦ ENNReal.ofReal (harqConditionalProductGainPDF P σ ρ δ (Complex.normSq α₀) x)) := by
  have hΩ : ∀ k, 0 < harqScale P σ ρ δ k := fun k ↦ harqScale_pos (hP k) (hσ k) hρ hδ
  rw [harqProductGain_cond_eq_sum hP hσ hρ hδ α₀]
  simp_rw [show ∀ l : Fin K → ℕ, ENNReal.ofReal (harqCondWeight ρ δ (Complex.normSq α₀) l) •
      (harqGammaProdMeasure (harqScale P σ ρ δ) l).map harqProductGain =
    volume.withDensity (fun x ↦ ENNReal.ofReal
      (harqCondWeight ρ δ (Complex.normSq α₀) l * harqShiftedGammaProdPDF (harqScale P σ ρ δ) l x))
    from fun l ↦ by
      rw [harqGammaProdMeasure_map_productGain_eq_withDensity hK hΩ l,
        ← withDensity_smul _ (measurable_harqShiftedGammaProdPDF _ l).ennreal_ofReal]
      congr 1; ext x; simp only [Pi.smul_apply, smul_eq_mul,
        ← ENNReal.ofReal_mul (harqCondWeight_nonneg hρ hδ (Complex.normSq_nonneg α₀) l)]]
  rw [← withDensity_tsum (f := fun (l : Fin K → ℕ) (x : ℝ) ↦ ENNReal.ofReal
      (harqCondWeight ρ δ (Complex.normSq α₀) l * harqShiftedGammaProdPDF (harqScale P σ ρ δ) l x))
    fun l ↦ (measurable_const.mul (measurable_harqShiftedGammaProdPDF _ l)).ennreal_ofReal]
  congr 1; ext x; rw [ENNReal.tsum_apply, harqConditionalProductGainPDF_def]
  exact (ENNReal.ofReal_tsum_of_nonneg
    (fun l ↦ mul_nonneg (harqCondWeight_nonneg hρ hδ (Complex.normSq_nonneg α₀) l)
      (harqShiftedGammaProdPDF_nonneg hΩ l x))
    (summable_harqCondWeight_mul_harqShiftedGammaProdPDF hK hP hσ hρ hδ
      (Complex.normSq_nonneg α₀) x)).symm

private lemma finset_prod_rpow_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ} (y : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, (f i) ^ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private def harqMellinGammaBound (Ω s : ℝ) : ℝ :=
  ((Nat.ceil (max (s - 1) 0)).factorial : ℝ) /
    ((1 / 2 : ℝ) * Ω⁻¹) ^ Nat.ceil (max (s - 1) 0) * Real.exp ((1 / 2 : ℝ) * Ω⁻¹)

private lemma harqMellinGammaBound_nonneg {Ω : ℝ} (hΩ : 0 < Ω) (s : ℝ) :
    0 ≤ harqMellinGammaBound Ω s := by
  dsimp [harqMellinGammaBound]
  positivity

private lemma lintegral_exp_mul_gammaMeasure {Ω : ℝ} (hΩ : 0 < Ω) (l : ℕ) :
    ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (((1 / 2 : ℝ) * Ω⁻¹) * u))
        ∂(gammaMeasure (1 + (l : ℝ)) Ω⁻¹) =
      ENNReal.ofReal ((2 : ℝ) ^ (l + 1)) := by
  have ha : (0 : ℝ) < 1 + (l : ℝ) := by positivity
  have hr : 0 < Ω⁻¹ := inv_pos.mpr hΩ
  have hεlt : (1 / 2 : ℝ) * Ω⁻¹ < Ω⁻¹ := by linarith
  have hint := TauCeti.Probability.integrable_exp_mul_id_gammaMeasure ha hr hεlt
  have hmgf := TauCeti.Probability.mgf_id_gammaMeasure ha hr hεlt
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  change ENNReal.ofReal (ProbabilityTheory.mgf id (gammaMeasure (1 + (l : ℝ)) Ω⁻¹)
    ((1 / 2 : ℝ) * Ω⁻¹)) = _
  rw [hmgf, show 1 - (1 / 2 : ℝ) * Ω⁻¹ / Ω⁻¹ = (1 / 2 : ℝ) by field_simp [hr.ne']; ring,
    show -(1 + (l : ℝ)) = -((l + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow]
  norm_num

private lemma lintegral_one_add_rpow_gammaMeasure_le {Ω : ℝ} (hΩ : 0 < Ω) (l : ℕ) (s : ℝ) :
    ∫⁻ u : ℝ, ENNReal.ofReal ((1 + u) ^ (s - 1)) ∂(gammaMeasure (1 + (l : ℝ)) Ω⁻¹) ≤
      ENNReal.ofReal (harqMellinGammaBound Ω s * (2 : ℝ) ^ (l + 1)) := by
  let N : ℕ := Nat.ceil (max (s - 1) 0)
  let ε : ℝ := (1 / 2 : ℝ) * Ω⁻¹
  have hε : 0 < ε := mul_pos (by norm_num) (inv_pos.mpr hΩ)
  have hC_nn : 0 ≤ harqMellinGammaBound Ω s := harqMellinGammaBound_nonneg hΩ s
  calc ∫⁻ u : ℝ, ENNReal.ofReal ((1 + u) ^ (s - 1)) ∂(gammaMeasure (1 + (l : ℝ)) Ω⁻¹)
      ≤ ∫⁻ u : ℝ, ENNReal.ofReal (harqMellinGammaBound Ω s) *
          ENNReal.ofReal (Real.exp (ε * u)) ∂(gammaMeasure (1 + (l : ℝ)) Ω⁻¹) := by
        refine lintegral_mono_ae ?_
        filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure (1 + (l : ℝ)) Ω⁻¹] with u hu
        rw [← ENNReal.ofReal_mul hC_nn]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsN : s - 1 ≤ (N : ℝ) := (le_max_left (s - 1) 0).trans (Nat.le_ceil _)
        have hpow_le : (1 + u) ^ (s - 1) ≤ (1 + u) ^ N :=
          (Real.rpow_le_rpow_of_exponent_le (by linarith) hsN).trans_eq (Real.rpow_natCast _ _)
        have hexp_le := Real.pow_div_factorial_le_exp (ε * (1 + u)) (by positivity) N
        have hfac : 0 < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
        have hεpow : 0 < ε ^ N := pow_pos hε N
        have hmul_le : (1 + u) ^ N ≤ harqMellinGammaBound Ω s * Real.exp (ε * u) := by
          calc (1 + u) ^ N
              = ((N.factorial : ℝ) / ε ^ N) * ((ε * (1 + u)) ^ N / (N.factorial : ℝ)) := by
                rw [mul_pow (a := ε), div_mul_div_comm, ← mul_assoc,
                  mul_comm (N.factorial : ℝ) (ε ^ N), mul_assoc,
                  mul_div_mul_left _ _ hεpow.ne', mul_div_cancel_left₀ _ hfac.ne']
            _ ≤ ((N.factorial : ℝ) / ε ^ N) * Real.exp (ε * (1 + u)) :=
                mul_le_mul_of_nonneg_left hexp_le (by positivity)
            _ = harqMellinGammaBound Ω s * Real.exp (ε * u) := by
                dsimp [harqMellinGammaBound, N, ε]
                rw [show (1 / 2 : ℝ) * Ω⁻¹ * (1 + u) =
                    (1 / 2 : ℝ) * Ω⁻¹ + (1 / 2 : ℝ) * Ω⁻¹ * u by ring, Real.exp_add]
                ring
        exact hpow_le.trans hmul_le
    _ = ENNReal.ofReal (harqMellinGammaBound Ω s) *
          ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (ε * u)) ∂(gammaMeasure (1 + (l : ℝ)) Ω⁻¹) :=
        lintegral_const_mul _ (Measurable.ennreal_ofReal (by fun_prop))
    _ = ENNReal.ofReal (harqMellinGammaBound Ω s * (2 : ℝ) ^ (l + 1)) := by
        rw [lintegral_exp_mul_gammaMeasure hΩ l, ← ENNReal.ofReal_mul hC_nn]

private lemma lintegral_one_add_rpow_gammaMeasure_eq_ofReal {Ω : ℝ} (hΩ : 0 < Ω) (l : ℕ)
    (s : ℝ) :
    ∫⁻ u : ℝ, ENNReal.ofReal ((1 + u) ^ (s - 1)) ∂(gammaMeasure (1 + (l : ℝ)) Ω⁻¹) =
      ENNReal.ofReal (Ω⁻¹ ^ (1 + l) * harqTricomiPsi l s Ω⁻¹) := by
  have hlt : ∫⁻ u : ℝ, ENNReal.ofReal ((1 + u) ^ (s - 1))
      ∂(gammaMeasure (1 + (l : ℝ)) Ω⁻¹) < ⊤ :=
    lt_of_le_of_lt (lintegral_one_add_rpow_gammaMeasure_le hΩ l s) ENNReal.ofReal_lt_top
  rw [← integral_one_add_rpow_gammaMeasure_eq_harqTricomiPsi hΩ l s,
    integral_eq_lintegral_of_nonneg_ae (f := fun u : ℝ ↦ (1 + u) ^ (s - 1)) (by
        filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure (1 + (l : ℝ)) Ω⁻¹] with u hu
        exact Real.rpow_nonneg (by linarith) _)
      ((measurable_const.add measurable_id).pow_const (s - 1)).aestronglyMeasurable,
    ENNReal.ofReal_toReal hlt.ne]

private lemma one_add_rpow_gamma_nonneg {Ω : ℝ} (hΩ : 0 < Ω) (l : ℕ) (s : ℝ) :
    0 ≤ Ω⁻¹ ^ (1 + l) * harqTricomiPsi l s Ω⁻¹ := by
  rw [← integral_one_add_rpow_gammaMeasure_eq_harqTricomiPsi hΩ l s]
  refine integral_nonneg_of_ae ?_
  filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure (1 + (l : ℝ)) Ω⁻¹] with u hu
  exact Real.rpow_nonneg (by linarith) _

private lemma lintegral_rpow_productGain_gammaProd {K : ℕ} {Ω : Fin K → ℝ} (hΩ : ∀ k, 0 < Ω k)
    (l : Fin K → ℕ) (s : ℝ) :
    ∫⁻ x : ℝ, ENNReal.ofReal (x ^ (s - 1))
        ∂((harqGammaProdMeasure Ω l).map harqProductGain) =
      ENNReal.ofReal (∏ k : Fin K, ((Ω k)⁻¹ ^ (1 + l k) * harqTricomiPsi (l k) s (Ω k)⁻¹)) := by
  have : ∀ k : Fin K, IsProbabilityMeasure (gammaMeasure (1 + (l k : ℝ)) (Ω k)⁻¹) := fun k ↦
    isProbabilityMeasure_gammaMeasure (by positivity) (inv_pos.mpr (hΩ k))
  rw [lintegral_map (f := fun x : ℝ ↦ ENNReal.ofReal (x ^ (s - 1)))
      ((measurable_id.pow_const (s - 1)).ennreal_ofReal) measurable_harqProductGain,
    lintegral_congr_ae (by
      filter_upwards [ae_pos_harqGammaProdMeasure Ω l] with r hr
      rw [harqProductGain_def, finset_prod_rpow_nonneg _ _ (fun k _ ↦ by linarith [hr k]),
        ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ Real.rpow_nonneg (by linarith [hr k]) _)]),
    harqGammaProdMeasure_def,
    TauCeti.lintegral_fintype_prod_eq_prod (f := fun _ (u : ℝ) ↦ ENNReal.ofReal ((1 + u) ^ (s - 1)))
      _ fun _ ↦ ((measurable_const.add measurable_id).pow_const (s - 1)).ennreal_ofReal]
  simp_rw [lintegral_one_add_rpow_gammaMeasure_eq_ofReal (hΩ _) _ s]
  exact (ENNReal.ofReal_prod_of_nonneg fun k _ ↦ one_add_rpow_gamma_nonneg (hΩ k) (l k) s).symm

private lemma harqCondWeight_mul_prod_two_pow {K : ℕ} (ρ : ℝ) (δ : ℕ) (t : ℝ)
    (l : Fin K → ℕ) :
    harqCondWeight ρ δ t l * ∏ k : Fin K, (2 : ℝ) ^ (l k) =
      Real.exp (t * ∑ k : Fin K, harqWeightRatio ρ δ k) *
        harqCondWeight ρ δ (2 * t) l := by
  set Q : ℝ := ∑ k : Fin K, harqWeightRatio ρ δ k
  set S : ℕ := ∑ k : Fin K, l k
  have hexp : Real.exp (t * Q) * Real.exp (-(t * Q)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [harqCondWeight_def, harqCondWeight_def, Finset.prod_pow_eq_pow_sum, mul_pow,
    show -(2 * t) * Q = -(t * Q) + -(t * Q) by ring, Real.exp_add]
  calc t ^ S * Real.exp (-t * Q) *
        (∏ k : Fin K, harqWeightRatio ρ δ k ^ l k / ((l k).factorial : ℝ)) * (2 : ℝ) ^ S
      = (Real.exp (t * Q) * Real.exp (-(t * Q))) *
          (t ^ S * Real.exp (-t * Q) *
            (∏ k : Fin K, harqWeightRatio ρ δ k ^ l k / ((l k).factorial : ℝ)) *
              (2 : ℝ) ^ S) := by
          rw [hexp, one_mul]
    _ = Real.exp (t * Q) * ((2 : ℝ) ^ S * t ^ S *
          (Real.exp (-(t * Q)) * Real.exp (-(t * Q))) *
          ∏ k : Fin K, harqWeightRatio ρ δ k ^ l k / ((l k).factorial : ℝ)) := by
          rw [neg_mul]; ring

/-- Conditioned on `α₀ : ℂ`, for all `s : ℝ`, `E[G ^ (s - 1) | α₀]` equals
`harqConditionalMellinTransform`. -/
theorem integral_rpow_productGain_cond_eq_harqConditionalMellinTransform (hP : ∀ k, 0 < P k)
    (hσ : ∀ k, σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ) (α₀ : ℂ) (s : ℝ) :
    ∫ α : Fin K → ℂ, (harqProductGain (harqSNR P σ ρ δ α₀ α)) ^ (s - 1)
        ∂(Measure.pi fun _ : Fin K ↦ TauCeti.Probability.properComplexGaussianScalar) =
      harqConditionalMellinTransform P σ ρ δ (Complex.normSq α₀) s := by
  have hΩ : ∀ k, 0 < harqScale P σ ρ δ k := fun k ↦ harqScale_pos (hP k) (hσ k) hρ hδ
  have hm_G : Measurable (fun α : Fin K → ℂ ↦ harqProductGain (harqSNR P σ ρ δ α₀ α)) :=
    measurable_harqProductGain.comp
      ((measurable_harqSNR P σ ρ δ).comp (measurable_const.prodMk measurable_id))
  have hmeas_rpow : Measurable fun x : ℝ ↦ x ^ (s - 1) := measurable_id.pow_const (s - 1)
  let F : (Fin K → ℕ) → ℝ := fun l ↦ ∏ k : Fin K,
    ((harqScale P σ ρ δ k)⁻¹ ^ (1 + l k) * harqTricomiPsi (l k) s (harqScale P σ ρ δ k)⁻¹)
  have hterm_nn : ∀ l, 0 ≤ harqCondWeight ρ δ (Complex.normSq α₀) l * F l := fun l ↦
    mul_nonneg (harqCondWeight_nonneg hρ hδ (Complex.normSq_nonneg α₀) l)
      (Finset.prod_nonneg fun k _ ↦ one_add_rpow_gamma_nonneg (hΩ k) (l k) s)
  let M : ℝ := ∏ k : Fin K, (2 * harqMellinGammaBound (harqScale P σ ρ δ k) s)
  have hF_le : ∀ l : Fin K → ℕ, F l ≤ M * ∏ k : Fin K, (2 : ℝ) ^ (l k) := fun l ↦ by
    have hk_le : ∀ k : Fin K,
        (harqScale P σ ρ δ k)⁻¹ ^ (1 + l k) * harqTricomiPsi (l k) s (harqScale P σ ρ δ k)⁻¹ ≤
          (2 * harqMellinGammaBound (harqScale P σ ρ δ k) s) * (2 : ℝ) ^ (l k) := fun k ↦ by
      have hC_nn := harqMellinGammaBound_nonneg (hΩ k) s
      have h1 := lintegral_one_add_rpow_gammaMeasure_le (hΩ k) (l k) s
      rw [lintegral_one_add_rpow_gammaMeasure_eq_ofReal (hΩ k) (l k) s, pow_succ',
        ← mul_assoc, mul_comm (harqMellinGammaBound _ _)] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    calc F l
        ≤ ∏ k : Fin K, ((2 * harqMellinGammaBound (harqScale P σ ρ δ k) s) * (2 : ℝ) ^ (l k)) :=
          Finset.prod_le_prod₀ (fun k _ ↦ one_add_rpow_gamma_nonneg (hΩ k) (l k) s)
            fun k _ ↦ hk_le k
      _ = M * ∏ k : Fin K, (2 : ℝ) ^ (l k) := Finset.prod_mul_distrib
  have hsumm : Summable fun l ↦ harqCondWeight ρ δ (Complex.normSq α₀) l * F l :=
    Summable.of_nonneg_of_le hterm_nn (fun l ↦ by
      calc harqCondWeight ρ δ (Complex.normSq α₀) l * F l
          ≤ harqCondWeight ρ δ (Complex.normSq α₀) l * (M * ∏ k : Fin K, (2 : ℝ) ^ (l k)) :=
            mul_le_mul_of_nonneg_left (hF_le l)
              (harqCondWeight_nonneg hρ hδ (Complex.normSq_nonneg α₀) l)
        _ = (M * Real.exp (Complex.normSq α₀ * ∑ k : Fin K, harqWeightRatio ρ δ k)) *
              harqCondWeight ρ δ (2 * Complex.normSq α₀) l := by
            rw [← mul_assoc, mul_comm (harqCondWeight _ _ _ l) M, mul_assoc,
              harqCondWeight_mul_prod_two_pow, mul_assoc])
      ((summable_harqCondWeight ρ δ (2 * Complex.normSq α₀)).mul_left _)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun α ↦ Real.rpow_nonneg
        (harqProductGain_pos fun k ↦ harqSNR_nonneg σ ρ δ α₀ α (hP k).le).le _)
      (hmeas_rpow.comp hm_G).aestronglyMeasurable,
    ← lintegral_map (f := fun x : ℝ ↦ ENNReal.ofReal (x ^ (s - 1)))
      (g := fun α : Fin K → ℂ ↦ harqProductGain (harqSNR P σ ρ δ α₀ α))
      hmeas_rpow.ennreal_ofReal hm_G,
    harqProductGain_cond_eq_sum hP hσ hρ hδ α₀, lintegral_sum_measure]
  simp_rw [show ∀ l : Fin K → ℕ, ∫⁻ x : ℝ, ENNReal.ofReal (x ^ (s - 1))
        ∂(ENNReal.ofReal (harqCondWeight ρ δ (Complex.normSq α₀) l) •
          (harqGammaProdMeasure (harqScale P σ ρ δ) l).map harqProductGain) =
      ENNReal.ofReal (harqCondWeight ρ δ (Complex.normSq α₀) l * F l) from fun l ↦ by
      rw [lintegral_smul_measure, smul_eq_mul, lintegral_rpow_productGain_gammaProd hΩ l s,
        ENNReal.ofReal_mul (harqCondWeight_nonneg hρ hδ (Complex.normSq_nonneg α₀) l)]]
  rw [← ENNReal.ofReal_tsum_of_nonneg hterm_nn hsumm,
    ENNReal.toReal_ofReal (tsum_nonneg hterm_nn), harqConditionalMellinTransform_def]
  congr 1; ext l; dsimp only [F]
  rw [harqCondWeight_def, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_; rw [inv_pow]; ring

/-- For `1 ≤ K`, `0 ≤ t`, and all `s : ℝ`, the Mellin integral of
`harqConditionalProductGainPDF` equals `harqConditionalMellinTransform P σ ρ δ t s`. -/
theorem integral_rpow_harqConditionalProductGainPDF_eq_harqConditionalMellinTransform (hK : 1 ≤ K)
    (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ) {t : ℝ} (ht : 0 ≤ t)
    (s : ℝ) : ∫ x in Ioi 0, x ^ (s - 1) * harqConditionalProductGainPDF P σ ρ δ t x =
      harqConditionalMellinTransform P σ ρ δ t s := by
  let α₀ : ℂ := ((Real.sqrt t : ℝ) : ℂ)
  have hnormSq : Complex.normSq α₀ = t := by rw [Complex.normSq_ofReal, ← sq, Real.sq_sqrt ht]
  have hm_G : Measurable (fun α : Fin K → ℂ ↦ harqProductGain (harqSNR P σ ρ δ α₀ α)) :=
    measurable_harqProductGain.comp
      ((measurable_harqSNR P σ ρ δ).comp (measurable_const.prodMk measurable_id))
  have h1 := integral_rpow_productGain_cond_eq_harqConditionalMellinTransform hP hσ hρ hδ α₀ s
  rw [hnormSq] at h1
  rw [← h1, ← integral_map (f := fun x : ℝ ↦ x ^ (s - 1)) hm_G.aemeasurable
      (measurable_id.pow_const (s - 1)).aestronglyMeasurable,
    harqProductGain_cond_eq_withDensity hK hP hσ hρ hδ α₀, hnormSq,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_harqConditionalProductGainPDF P σ ρ δ t).aemeasurable
      (ae_of_all _ (harqConditionalProductGainPDF_nonneg hP hσ hρ hδ ht))]
  simp_rw [smul_eq_mul, mul_comm (harqConditionalProductGainPDF P σ ρ δ t _)]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    rw [harqConditionalProductGainPDF_of_lt_one P σ ρ δ t
      (lt_of_le_of_lt (not_lt.mp hx) zero_lt_one), mul_zero]

/-! ### Shared Fading Marginalization (Eq. (12)) and Theorem 1 (Eqs. (14)–(15)) -/

/-- The shared fading exponential PDF `harqSharedFadingPDF` integrates to `1` over `(0, ∞)`. -/
theorem integral_harqSharedFadingPDF_eq_one : ∫ t in Ioi 0, harqSharedFadingPDF t = 1 := by
  have hcongr : ∀ t ∈ Ioi (0 : ℝ),
      harqSharedFadingPDF t = t ^ ((1 : ℝ) - 1) * Real.exp (-((1 : ℝ) * t)) := fun t ht ↦ by
    rw [harqSharedFadingPDF_of_nonneg (le_of_lt ht), sub_self, Real.rpow_zero, one_mul, one_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    Real.integral_rpow_mul_exp_neg_mul_Ioi zero_lt_one zero_lt_one]; simp [Real.Gamma_one]

private theorem harqSharedFadingPDF_nonneg_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ harqSharedFadingPDF t := by
  rw [harqSharedFadingPDF_of_nonneg ht]; exact (Real.exp_pos _).le

private theorem integrableOn_harqSharedFadingPDF_Ioi : IntegrableOn harqSharedFadingPDF (Ioi 0) :=
  (integrableOn_exp_neg_Ioi 0).congr_fun
    (fun _ ht ↦ (harqSharedFadingPDF_of_nonneg (le_of_lt ht)).symm) measurableSet_Ioi

private theorem measurable_harqSharedFadingPDF : Measurable harqSharedFadingPDF := by
  rw [show harqSharedFadingPDF = fun t : ℝ ↦ if 0 ≤ t then Real.exp (-t) else 0 from
    funext harqSharedFadingPDF_def]
  exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

/-- Marginalizing `harqCondWeight` over `harqSharedFadingPDF` yields `harqWeight ρ δ l`. -/
theorem integral_conditionalWeight_mul_harqSharedFadingPDF (hρ : |ρ| < 1) (hδ : 1 ≤ δ)
    (l : Fin K → ℕ) :
    ∫ t in Ioi 0, harqCondWeight ρ δ t l * harqSharedFadingPDF t = harqWeight ρ δ l := by
  set S : ℕ := ∑ k : Fin K, l k; set Q : ℝ := ∑ k : Fin K, harqWeightRatio ρ δ k
  set C : ℝ := ∏ k : Fin K, (harqWeightRatio ρ δ k ^ l k / ((l k).factorial : ℝ))
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun k _ ↦ harqWeightRatio_nonneg hρ hδ k
  have hcongr : ∀ t ∈ Ioi (0 : ℝ), harqCondWeight ρ δ t l * harqSharedFadingPDF t =
      C * (t ^ ((1 + (S : ℝ)) - 1) * Real.exp (-((1 + Q) * t))) := fun t ht ↦ by
    rw [harqCondWeight_def, harqSharedFadingPDF_of_nonneg (le_of_lt ht), add_sub_cancel_left,
      Real.rpow_natCast, show Real.exp (-((1 + Q) * t)) = Real.exp (-t * Q) * Real.exp (-t) by
        rw [← Real.exp_add]; congr 1; ring]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) (by linarith),
    show Real.Gamma (1 + (S : ℝ)) = (S.factorial : ℝ) by
      rw [add_comm (1 : ℝ), Real.Gamma_nat_eq_factorial],
    show 1 / (1 + Q) = harqSuccessWeight K ρ δ by rw [one_div, harqSuccessWeight_def],
    show (harqSuccessWeight K ρ δ) ^ (1 + (S : ℝ)) =
        harqSuccessWeight K ρ δ * (harqSuccessWeight K ρ δ) ^ S by
      rw [show (1 : ℝ) + (S : ℝ) = ((1 + S : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, pow_add, pow_one], harqWeight_def]
  have hprod : (harqSuccessWeight K ρ δ) ^ S * C =
      ∏ k : Fin K, (harqCatWeight ρ δ k ^ l k / ((l k).factorial : ℝ)) := by
    dsimp [S, C]; rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_; rw [harqCatWeight_def, mul_pow]; ring
  rw [← hprod]; ring

/-- Marginal product-gain PDF `f_G(x)` defined via Eq. (12). -/
def harqProductGainPDF (P σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (x : ℝ) : ℝ :=
  ∫ t in Ioi 0, harqConditionalProductGainPDF P σ ρ δ t x * harqSharedFadingPDF t

/-- Unfolds `harqProductGainPDF`. -/
theorem harqProductGainPDF_def (P σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (x : ℝ) :
    harqProductGainPDF P σ ρ δ x =
      ∫ t in Ioi 0, harqConditionalProductGainPDF P σ ρ δ t x * harqSharedFadingPDF t := by rfl

private theorem integrableOn_condProductGainPDF_mul_sharedFading (hK : 1 ≤ K) (hP : ∀ k, 0 < P k)
    (hσ : ∀ k, σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ) (x : ℝ) : IntegrableOn
      (fun t ↦ harqConditionalProductGainPDF P σ ρ δ t x * harqSharedFadingPDF t) (Ioi 0) := by
  refine (integrableOn_harqSharedFadingPDF_Ioi.const_mul (harqScale P σ ρ δ ⟨0, hK⟩)⁻¹).mono'
    (((measurable_uncurry_harqConditionalProductGainPDF P σ ρ δ).comp
      (measurable_id.prodMk measurable_const)).mul
        measurable_harqSharedFadingPDF).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hnn_e := harqSharedFadingPDF_nonneg_of_nonneg ht.le
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (harqConditionalProductGainPDF_nonneg hP hσ hρ hδ ht.le x) hnn_e)]
  exact mul_le_mul_of_nonneg_right
    (harqConditionalProductGainPDF_le_inv_scale hK hP hσ hρ hδ ht.le x) hnn_e

/-- `harqProductGainPDF` is nonnegative everywhere. -/
theorem harqProductGainPDF_nonneg (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (hρ : |ρ| < 1)
    (hδ : 1 ≤ δ) (x : ℝ) : 0 ≤ harqProductGainPDF P σ ρ δ x := by
  rw [harqProductGainPDF_def]
  exact setIntegral_nonneg measurableSet_Ioi fun t ht ↦
    mul_nonneg (harqConditionalProductGainPDF_nonneg hP hσ hρ hδ ht.le x)
      (harqSharedFadingPDF_nonneg_of_nonneg ht.le)

/-- `harqProductGainPDF` vanishes for `x < 1`. -/
theorem harqProductGainPDF_of_lt_one (P σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) {x : ℝ} (hx : x < 1) :
    harqProductGainPDF P σ ρ δ x = 0 := by
  rw [harqProductGainPDF_def]
  simp_rw [harqConditionalProductGainPDF_of_lt_one P σ ρ δ _ hx, zero_mul, integral_zero]

/-- `harqProductGainPDF P σ ρ δ` is measurable on `ℝ`. -/
@[fun_prop] theorem measurable_harqProductGainPDF (P σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) :
    Measurable (harqProductGainPDF P σ ρ δ) := by
  rw [show harqProductGainPDF P σ ρ δ = fun x ↦ ∫ t in Ioi 0,
      harqConditionalProductGainPDF P σ ρ δ t x * harqSharedFadingPDF t from
    funext (harqProductGainPDF_def P σ ρ δ)]
  exact (StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))
    ((((measurable_uncurry_harqConditionalProductGainPDF P σ ρ δ).comp measurable_swap).mul
      (measurable_harqSharedFadingPDF.comp measurable_snd)).stronglyMeasurable)).measurable

/-- Uniform upper bound `harqProductGainPDF P σ ρ δ x ≤ (harqScale P σ ρ δ ⟨0, hK⟩)⁻¹`. -/
theorem harqProductGainPDF_le_inv_scale (hK : 1 ≤ K) (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0)
    (hρ : |ρ| < 1) (hδ : 1 ≤ δ) (x : ℝ) :
    harqProductGainPDF P σ ρ δ x ≤ (harqScale P σ ρ δ ⟨0, hK⟩)⁻¹ := by
  rw [harqProductGainPDF_def]
  calc ∫ t in Ioi 0, harqConditionalProductGainPDF P σ ρ δ t x * harqSharedFadingPDF t
      ≤ ∫ t in Ioi 0, (harqScale P σ ρ δ ⟨0, hK⟩)⁻¹ * harqSharedFadingPDF t :=
        setIntegral_mono_on (integrableOn_condProductGainPDF_mul_sharedFading hK hP hσ hρ hδ x)
          (integrableOn_harqSharedFadingPDF_Ioi.const_mul _) measurableSet_Ioi fun t ht ↦
            mul_le_mul_of_nonneg_right
              (harqConditionalProductGainPDF_le_inv_scale hK hP hσ hρ hδ ht.le x)
              (harqSharedFadingPDF_nonneg_of_nonneg ht.le)
    _ = (harqScale P σ ρ δ ⟨0, hK⟩)⁻¹ := by
        rw [integral_const_mul, integral_harqSharedFadingPDF_eq_one, mul_one]

private theorem summable_harqWeight_mul_harqShiftedGammaProdPDF (hK : 1 ≤ K) (hP : ∀ k, 0 < P k)
    (hσ : ∀ k, σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ) (x : ℝ) : Summable fun l : Fin K → ℕ ↦
      harqWeight ρ δ l * harqShiftedGammaProdPDF (harqScale P σ ρ δ) l x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hK
  have hΩ : ∀ k, 0 < harqScale P σ ρ δ k := fun k ↦ harqScale_pos (hP k) (hσ k) hρ hδ
  exact Summable.of_nonneg_of_le
    (fun l ↦ mul_nonneg (harqWeight_nonneg hρ hδ l) (harqShiftedGammaProdPDF_nonneg hΩ l x))
    (fun l ↦ mul_le_mul_of_nonneg_left (harqShiftedGammaProdPDF_le_inv_scale hΩ l x)
      (harqWeight_nonneg hρ hδ l)) ((summable_harqWeight hρ hδ).mul_right _)

private theorem integrableOn_condWeight_mul_sharedFading (hρ : |ρ| < 1) (hδ : 1 ≤ δ)
    (l : Fin K → ℕ) :
    IntegrableOn (fun t ↦ harqCondWeight ρ δ t l * harqSharedFadingPDF t) (Ioi 0) := by
  refine integrableOn_harqSharedFadingPDF_Ioi.mono'
    ((measurable_harqCondWeight ρ δ l).mul measurable_harqSharedFadingPDF).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hnn_e := harqSharedFadingPDF_nonneg_of_nonneg ht.le
  have hw_le : harqCondWeight ρ δ t l ≤ 1 := by
    rw [← tsum_harqCondWeight (K := K) ρ δ t]
    exact (summable_harqCondWeight ρ δ t).le_tsum l fun m _ ↦ harqCondWeight_nonneg hρ hδ ht.le m
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (harqCondWeight_nonneg hρ hδ ht.le l) hnn_e)]
  exact (mul_le_mul_of_nonneg_right hw_le hnn_e).trans_eq (one_mul _)

/-- Theorem 1 (Eqs. (14)–(15)): the marginal product-gain PDF `harqProductGainPDF` equals the
negative-multinomial mixture series `∑' l, harqWeight ρ δ l * harqShiftedGammaProdPDF Ω l x`. -/
theorem harqProductGainPDF_eq_tsum (hK : 1 ≤ K) (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0)
    (hρ : |ρ| < 1) (hδ : 1 ≤ δ) (x : ℝ) : harqProductGainPDF P σ ρ δ x =
      ∑' l : Fin K → ℕ, harqWeight ρ δ l * harqShiftedGammaProdPDF (harqScale P σ ρ δ) l x := by
  have hΩ : ∀ k, 0 < harqScale P σ ρ δ k := fun k ↦ harqScale_pos (hP k) (hσ k) hρ hδ
  have hnn : ∀ l, 0 ≤ harqWeight ρ δ l * harqShiftedGammaProdPDF (harqScale P σ ρ δ) l x := fun l ↦
    mul_nonneg (harqWeight_nonneg hρ hδ l) (harqShiftedGammaProdPDF_nonneg hΩ l x)
  rw [harqProductGainPDF_def,
    integral_eq_lintegral_of_nonneg_ae
      (f := fun t : ℝ ↦ harqConditionalProductGainPDF P σ ρ δ t x * harqSharedFadingPDF t) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg (harqConditionalProductGainPDF_nonneg hP hσ hρ hδ ht.le x)
          (harqSharedFadingPDF_nonneg_of_nonneg ht.le))
      (((measurable_uncurry_harqConditionalProductGainPDF P σ ρ δ).comp
        (measurable_id.prodMk measurable_const)).mul
          measurable_harqSharedFadingPDF).aestronglyMeasurable,
    lintegral_congr_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [harqConditionalProductGainPDF_def, ← tsum_mul_right,
        ENNReal.ofReal_tsum_of_nonneg (fun l ↦ mul_nonneg (mul_nonneg
          (harqCondWeight_nonneg hρ hδ ht.le l) (harqShiftedGammaProdPDF_nonneg hΩ l x))
          (harqSharedFadingPDF_nonneg_of_nonneg ht.le))
          ((summable_harqCondWeight_mul_harqShiftedGammaProdPDF hK hP hσ hρ hδ ht.le x).mul_right
            _)]),
    lintegral_tsum (f := fun (l : Fin K → ℕ) (t : ℝ) ↦ ENNReal.ofReal (harqCondWeight ρ δ t l *
      harqShiftedGammaProdPDF (harqScale P σ ρ δ) l x * harqSharedFadingPDF t)) fun l ↦
      (((measurable_harqCondWeight ρ δ l).mul measurable_const).mul
        measurable_harqSharedFadingPDF).ennreal_ofReal.aemeasurable]
  simp_rw [show ∀ l : Fin K → ℕ, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (harqCondWeight ρ δ t l *
        harqShiftedGammaProdPDF (harqScale P σ ρ δ) l x * harqSharedFadingPDF t) =
      ENNReal.ofReal (harqWeight ρ δ l * harqShiftedGammaProdPDF (harqScale P σ ρ δ) l x) from
    fun l ↦ by
      simp_rw [show ∀ t : ℝ, harqCondWeight ρ δ t l * harqShiftedGammaProdPDF (harqScale P σ ρ δ)
          l x * harqSharedFadingPDF t = harqShiftedGammaProdPDF (harqScale P σ ρ δ) l x *
          (harqCondWeight ρ δ t l * harqSharedFadingPDF t) from fun _ ↦ by ring,
        ENNReal.ofReal_mul (harqShiftedGammaProdPDF_nonneg hΩ l x)]
      rw [lintegral_const_mul _
          (f := fun t : ℝ ↦ ENNReal.ofReal (harqCondWeight ρ δ t l * harqSharedFadingPDF t))
          ((measurable_harqCondWeight ρ δ l).mul measurable_harqSharedFadingPDF).ennreal_ofReal,
        ← ofReal_integral_eq_lintegral_ofReal (integrableOn_condWeight_mul_sharedFading hρ hδ l)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
              exact mul_nonneg (harqCondWeight_nonneg hρ hδ ht.le l)
                (harqSharedFadingPDF_nonneg_of_nonneg ht.le)),
        integral_conditionalWeight_mul_harqSharedFadingPDF hρ hδ l,
        ← ENNReal.ofReal_mul (harqShiftedGammaProdPDF_nonneg hΩ l x), mul_comm]]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn
      (summable_harqWeight_mul_harqShiftedGammaProdPDF hK hP hσ hρ hδ x),
    ENNReal.toReal_ofReal (tsum_nonneg hnn)]

/-- Expectation of `f : (Fin K → ℕ) → ℝ` under `harqNegativeMultinomialMeasure K ρ δ`. -/
theorem integral_harqNegativeMultinomialMeasure_eq_tsum (hρ : |ρ| < 1) (hδ : 1 ≤ δ)
    (f : (Fin K → ℕ) → ℝ) : ∫ l, f l ∂(harqNegativeMultinomialMeasure K ρ δ) =
      ∑' l : Fin K → ℕ, harqWeight ρ δ l * f l := by
  have hnorm : harqSuccessWeight K ρ δ + ∑ k : Fin K, (harqCatWeightNNReal ρ δ k : ℝ) = 1 := by
    simp only [harqCatWeightNNReal_coe hρ hδ]; exact harqSuccessWeight_add_sum_harqCatWeight hρ hδ
  rw [harqNegativeMultinomialMeasure_def,
    TauCeti.Probability.negativeMultinomialMeasure_eq_sum_dirac
      zero_le_one (harqSuccessWeight_pos K hρ hδ) hnorm,
    integral_sum_dirac (x := fun l ↦ l) (fun l ↦ by
      rw [TauCeti.Probability.negativeMultinomialWeight_eq_ofReal]; exact ENNReal.ofReal_ne_top)]
  congr 1; ext l
  rw [TauCeti.Probability.negativeMultinomialWeight_toReal zero_le_one
    (harqSuccessWeight_pos K hρ hδ).le, ← harqWeight_eq_negativeMultinomialWeightReal hρ hδ l,
    smul_eq_mul]

/-- Theorem 1 (expectation form): `harqProductGainPDF P σ ρ δ x` equals `E_l[f_{A_l}(x)]`. -/
theorem harqProductGainPDF_eq_expectation_negativeMultinomial (hK : 1 ≤ K) (hP : ∀ k, 0 < P k)
    (hσ : ∀ k, σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ) (x : ℝ) : harqProductGainPDF P σ ρ δ x =
      ∫ l, harqShiftedGammaProdPDF (harqScale P σ ρ δ) l x
        ∂(harqNegativeMultinomialMeasure K ρ δ) := by
  rw [harqProductGainPDF_eq_tsum hK hP hσ hρ hδ x,
    integral_harqNegativeMultinomialMeasure_eq_tsum hρ hδ]

/-- For `1 ≤ K`, `harqProductGainMeasure P σ ρ δ` has Lebesgue density `harqProductGainPDF`. -/
theorem harqProductGainMeasure_eq_withDensity (hK : 1 ≤ K) (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0)
    (hρ : |ρ| < 1) (hδ : 1 ≤ δ) : harqProductGainMeasure P σ ρ δ =
      volume.withDensity (fun x ↦ ENNReal.ofReal (harqProductGainPDF P σ ρ δ x)) := by
  ext s hs
  let μ₀ := TauCeti.Probability.properComplexGaussianScalar
  let μπ := Measure.pi fun _ : Fin K ↦ TauCeti.Probability.properComplexGaussianScalar
  have hm_all : Measurable fun p : ℂ × (Fin K → ℂ) ↦ harqProductGain (harqSNR P σ ρ δ p.1 p.2) :=
    measurable_harqProductGain.comp (measurable_harqSNR P σ ρ δ)
  let g : ℝ → ℝ≥0∞ := fun t ↦
    ∫⁻ x in s, ENNReal.ofReal (harqConditionalProductGainPDF P σ ρ δ t x) ∂volume
  have hg_meas : Measurable g :=
    (measurable_uncurry_harqConditionalProductGainPDF P σ ρ δ).ennreal_ofReal.lintegral_prod_right'
  have hstep1 : (∫⁻ α₀ : ℂ, μπ (Prod.mk α₀ ⁻¹' ((fun p : ℂ × (Fin K → ℂ) ↦
        harqProductGain (harqSNR P σ ρ δ p.1 p.2)) ⁻¹' s)) ∂μ₀) =
      ∫⁻ α₀ : ℂ, g (Complex.normSq α₀) ∂μ₀ := lintegral_congr fun α₀ ↦ by
    have hm_cond : Measurable fun α : Fin K → ℂ ↦ harqProductGain (harqSNR P σ ρ δ α₀ α) :=
      measurable_harqProductGain.comp
        ((measurable_harqSNR P σ ρ δ).comp (measurable_const.prodMk measurable_id))
    change μπ ((fun α : Fin K → ℂ ↦ harqProductGain (harqSNR P σ ρ δ α₀ α)) ⁻¹' s) = _
    rw [← Measure.map_apply hm_cond hs,
      harqProductGain_cond_eq_withDensity hK hP hσ hρ hδ α₀, withDensity_apply _ hs]
  have hmap_normSq : μ₀.map Complex.normSq = ProbabilityTheory.expMeasure 1 := by
    rw [show Complex.normSq = fun z : ℂ ↦ ‖z‖ ^ 2 from funext Complex.normSq_eq_norm_sq]
    exact TauCeti.Probability.map_norm_sq_properComplexGaussianScalar
  have hrestrict : ∫⁻ t : ℝ, ENNReal.ofReal (harqSharedFadingPDF t) * g t ∂volume =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (harqSharedFadingPDF t) * g t ∂volume := by
    rw [← lintegral_indicator measurableSet_Ioi]; refine lintegral_congr_ae ?_
    filter_upwards [ae_iff.mpr (by rw [show {t : ℝ | ¬t ≠ 0} = {0} from by ext t; simp]; simp)]
      with t ht
    by_cases hpos : 0 < t
    · rw [indicator_of_mem hpos]
    · rw [indicator_of_notMem hpos, harqSharedFadingPDF_of_neg (lt_of_le_of_ne (not_lt.mp hpos) ht),
        ENNReal.ofReal_zero, zero_mul]
  have hmul : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (harqSharedFadingPDF t) * g t =
      ∫⁻ x in s, ENNReal.ofReal
        (harqConditionalProductGainPDF P σ ρ δ t x * harqSharedFadingPDF t) ∂volume := fun t ht ↦ by
    dsimp only [g]
    rw [← lintegral_const_mul _ (measurable_harqConditionalProductGainPDF P σ ρ δ t).ennreal_ofReal]
    exact lintegral_congr fun x ↦ by
      rw [← ENNReal.ofReal_mul (harqSharedFadingPDF_nonneg_of_nonneg ht.le), mul_comm]
  have hF_meas : Measurable (Function.uncurry fun t x : ℝ ↦
      ENNReal.ofReal (harqConditionalProductGainPDF P σ ρ δ t x * harqSharedFadingPDF t)) :=
    ((measurable_uncurry_harqConditionalProductGainPDF P σ ρ δ).mul
      (measurable_harqSharedFadingPDF.comp measurable_fst)).ennreal_ofReal
  rw [harqProductGainMeasure_def, Measure.map_apply hm_all hs, harqInnovationMeasure_def,
    Measure.prod_apply (hs.preimage hm_all), hstep1,
    ← lintegral_map hg_meas Complex.continuous_normSq.measurable, hmap_normSq,
    harqSharedFading_hasLaw_withDensity,
    lintegral_withDensity_eq_lintegral_mul _ measurable_harqSharedFadingPDF.ennreal_ofReal hg_meas]
  simp only [Pi.mul_apply]
  rw [hrestrict, setLIntegral_congr_fun measurableSet_Ioi hmul,
    lintegral_lintegral_swap (μ := volume.restrict (Ioi (0 : ℝ))) (ν := volume.restrict s)
      hF_meas.aemeasurable, withDensity_apply _ hs]
  exact lintegral_congr fun x ↦ by
    rw [harqProductGainPDF_def, ofReal_integral_eq_lintegral_ofReal
      (integrableOn_condProductGainPDF_mul_sharedFading hK hP hσ hρ hδ x) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg (harqConditionalProductGainPDF_nonneg hP hσ hρ hδ ht.le x)
          (harqSharedFadingPDF_nonneg_of_nonneg ht.le))]

/-- For `1 ≤ K`, `harqProductGainPDF P σ ρ δ` is integrable on `ℝ`. -/
theorem integrable_harqProductGainPDF (hK : 1 ≤ K) (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0)
    (hρ : |ρ| < 1) (hδ : 1 ≤ δ) : Integrable (harqProductGainPDF P σ ρ δ) :=
  TauCeti.Probability.integrable_of_eq_withDensity
    (harqProductGainMeasure_eq_withDensity hK hP hσ hρ hδ)
    (measurable_harqProductGainPDF P σ ρ δ).aemeasurable
    (ae_of_all _ (harqProductGainPDF_nonneg hP hσ hρ hδ))

/-! ### Corollary 1, Exact Outage Probability, Zero-Correlation Reduction, and Remark 1 -/

private lemma measure_Iio_eq_Iic {μ : Measure ℝ} [NullSingletonClass μ] (a : ℝ) :
    μ (Iio a) = μ (Iic a) := by
  rw [← Iio_union_right,
    measure_union (disjoint_singleton_right.mpr (lt_irrefl a)) (measurableSet_singleton a),
    measure_singleton, add_zero]

/-- `harqProductGainCDF P σ ρ δ x` equals the integral of `harqProductGainPDF` over `(0, x]`. -/
theorem harqProductGainCDF_eq_integral_PDF (hK : 1 ≤ K) (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0)
    (hρ : |ρ| < 1) (hδ : 1 ≤ δ) (x : ℝ) :
    harqProductGainCDF P σ ρ δ x = ∫ t in Ioc 0 x, harqProductGainPDF P σ ρ δ t := by
  rw [harqProductGainCDF_def, harqProductGainMeasure_eq_withDensity hK hP hσ hρ hδ,
    TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_of_all _ (harqProductGainPDF_nonneg hP hσ hρ hδ)) measurableSet_Iic
      (measurable_harqProductGainPDF P σ ρ δ).aemeasurable.restrict]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Iic Ioc_subset_Iic_self
    fun t ht ↦ harqProductGainPDF_of_lt_one P σ ρ δ (by
      have : t ≤ 0 := by by_contra hgt; push Not at hgt; exact ht.2 ⟨hgt, ht.1⟩
      linarith)

/-- Corollary 1 (series form): `harqProductGainCDF` equals the negative-multinomial mixture of
shifted-Gamma product CDFs `F_{A_l}(x)`. -/
theorem harqProductGainCDF_eq_tsum (hK : 1 ≤ K) (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0)
    (hρ : |ρ| < 1) (hδ : 1 ≤ δ) (x : ℝ) : harqProductGainCDF P σ ρ δ x =
      ∑' l : Fin K → ℕ, harqWeight ρ δ l * harqShiftedGammaProdCDF (harqScale P σ ρ δ) l x := by
  have hΩ : ∀ k, 0 < harqScale P σ ρ δ k := fun k ↦ harqScale_pos (hP k) (hσ k) hρ hδ
  have hnn : ∀ l, 0 ≤ harqWeight ρ δ l * harqShiftedGammaProdCDF (harqScale P σ ρ δ) l x := fun l ↦
    mul_nonneg (harqWeight_nonneg hρ hδ l) (harqShiftedGammaProdCDF_nonneg _ l x)
  rw [harqProductGainCDF_eq_integral_PDF hK hP hσ hρ hδ x,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (harqProductGainPDF_nonneg hP hσ hρ hδ))
      (measurable_harqProductGainPDF P σ ρ δ).aestronglyMeasurable]
  simp_rw [show ∀ t : ℝ, ENNReal.ofReal (harqProductGainPDF P σ ρ δ t) = ∑' l : Fin K → ℕ,
      ENNReal.ofReal (harqWeight ρ δ l * harqShiftedGammaProdPDF (harqScale P σ ρ δ) l t) from
    fun t ↦ by
      rw [harqProductGainPDF_eq_tsum hK hP hσ hρ hδ t, ENNReal.ofReal_tsum_of_nonneg
        (fun l ↦ mul_nonneg (harqWeight_nonneg hρ hδ l) (harqShiftedGammaProdPDF_nonneg hΩ l t))
        (summable_harqWeight_mul_harqShiftedGammaProdPDF hK hP hσ hρ hδ t)]]
  rw [lintegral_tsum (f := fun (l : Fin K → ℕ) (t : ℝ) ↦ ENNReal.ofReal
      (harqWeight ρ δ l * harqShiftedGammaProdPDF (harqScale P σ ρ δ) l t)) fun l ↦
    (measurable_const.mul (measurable_harqShiftedGammaProdPDF _ l)).ennreal_ofReal.aemeasurable]
  simp_rw [show ∀ l : Fin K → ℕ, ∫⁻ t in Ioc 0 x, ENNReal.ofReal
        (harqWeight ρ δ l * harqShiftedGammaProdPDF (harqScale P σ ρ δ) l t) =
      ENNReal.ofReal (harqWeight ρ δ l * harqShiftedGammaProdCDF (harqScale P σ ρ δ) l x) from
    fun l ↦ by
      simp_rw [ENNReal.ofReal_mul (harqWeight_nonneg hρ hδ l)]
      rw [lintegral_const_mul _ (measurable_harqShiftedGammaProdPDF _ l).ennreal_ofReal,
        ← ofReal_integral_eq_lintegral_ofReal
          (integrable_harqShiftedGammaProdPDF hK hΩ l).integrableOn
          (ae_of_all _ (harqShiftedGammaProdPDF_nonneg hΩ l)),
        ← harqShiftedGammaProdCDF_eq_integral_PDF hK hΩ l,
        ← ENNReal.ofReal_mul (harqWeight_nonneg hρ hδ l)]]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn
      (summable_harqWeight_mul_harqShiftedGammaProdCDF hP hσ hρ hδ x),
    ENNReal.toReal_ofReal (tsum_nonneg hnn)]

/-- Corollary 1 (expectation form): `F_G(x) = E_l[F_{A_l}(x)]`. -/
theorem harqProductGainCDF_eq_expectation_negativeMultinomial (hK : 1 ≤ K) (hP : ∀ k, 0 < P k)
    (hσ : ∀ k, σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ) (x : ℝ) : harqProductGainCDF P σ ρ δ x =
      ∫ l, harqShiftedGammaProdCDF (harqScale P σ ρ δ) l x
        ∂(harqNegativeMultinomialMeasure K ρ δ) := by
  rw [harqProductGainCDF_eq_tsum hK hP hσ hρ hδ x,
    integral_harqNegativeMultinomialMeasure_eq_tsum hρ hδ]

/-- For `1 ≤ K`, the exact outage probability `Pr(I_K < R)` equals `F_G(2 ^ R)`. -/
theorem harqOutageProb_eq_productGainCDF (hK : 1 ≤ K) (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0)
    (hρ : |ρ| < 1) (hδ : 1 ≤ δ) (R : ℝ) :
    harqOutageProb P σ ρ δ R = harqProductGainCDF P σ ρ δ ((2 : ℝ) ^ R) := by
  rw [harqOutageProb_eq_productGainMeasure_Iio (fun k ↦ (hP k).le) ρ δ R, harqProductGainCDF_def]
  have : NullSingletonClass (harqProductGainMeasure P σ ρ δ) := by
    rw [harqProductGainMeasure_eq_withDensity hK hP hσ hρ hδ]; infer_instance
  rw [measureReal_def, measureReal_def, measure_Iio_eq_Iic]

/-- Eq. (18) (series form): `harqOutageProb P σ ρ δ R = ∑' l, W_l * F_{A_l}(2 ^ R)`. -/
theorem harqOutageProb_eq_tsum (hK : 1 ≤ K) (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0)
    (hρ : |ρ| < 1) (hδ : 1 ≤ δ) (R : ℝ) : harqOutageProb P σ ρ δ R = ∑' l : Fin K → ℕ,
      harqWeight ρ δ l * harqShiftedGammaProdCDF (harqScale P σ ρ δ) l ((2 : ℝ) ^ R) := by
  rw [harqOutageProb_eq_productGainCDF hK hP hσ hρ hδ R, harqProductGainCDF_eq_tsum hK hP hσ hρ hδ]

/-- Eq. (18) (expectation form): `harqOutageProb P σ ρ δ R = E_l[F_{A_l}(2 ^ R)]`. -/
theorem harqOutageProb_eq_expectation_negativeMultinomial (hK : 1 ≤ K) (hP : ∀ k, 0 < P k)
    (hσ : ∀ k, σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ) (R : ℝ) : harqOutageProb P σ ρ δ R = ∫ l,
      harqShiftedGammaProdCDF (harqScale P σ ρ δ) l ((2 : ℝ) ^ R)
        ∂(harqNegativeMultinomialMeasure K ρ δ) := by
  rw [harqOutageProb_eq_productGainCDF hK hP hσ hρ hδ R,
    harqProductGainCDF_eq_expectation_negativeMultinomial hK hP hσ hρ hδ]

/-- At `ρ = 0` and `1 ≤ δ`, the negative-multinomial success weight equals `1`. -/
@[simp] theorem harqSuccessWeight_zero_corr (K : ℕ) (hδ : 1 ≤ δ) :
    harqSuccessWeight K 0 δ = 1 := by simp [harqSuccessWeight_def, hδ]

/-- At `ρ = 0` and `1 ≤ δ`, all category weights vanish. -/
@[simp] theorem harqCatWeight_zero_corr (hδ : 1 ≤ δ) (k : Fin K) :
    harqCatWeight 0 δ k = 0 := by simp [harqCatWeight_def, hδ]

/-- At `ρ = 0` and `1 ≤ δ`, all non-zero multi-indices have zero mixture weight. -/
theorem harqWeight_zero_corr_of_ne_zero (hδ : 1 ≤ δ) {l : Fin K → ℕ} (hl : l ≠ 0) :
    harqWeight 0 δ l = 0 := by
  obtain ⟨k, hk⟩ : ∃ k : Fin K, l k ≠ 0 := by by_contra h; push Not at h; exact hl (funext h)
  rw [harqWeight_def]
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ k) ?_)
  rw [harqCatWeight_zero_corr hδ k, zero_pow hk, zero_div]

/-- At `ρ = 0` and `1 ≤ δ`, `harqScale P σ 0 δ k = P k * (σ k) ^ 2`. -/
@[simp] theorem harqScale_zero_corr (P σ : Fin K → ℝ) (hδ : 1 ≤ δ) (k : Fin K) :
    harqScale P σ 0 δ k = P k * (σ k) ^ 2 := by simp [harqScale_def, hδ]

/-- Under independent Rayleigh fading (`ρ = 0`, `1 ≤ δ`, `1 ≤ K`), `F_G(x) = F_{A_0}(x)`. -/
theorem harqProductGainCDF_zero_corr (hK : 1 ≤ K) (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0)
    (hδ : 1 ≤ δ) (x : ℝ) : harqProductGainCDF P σ 0 δ x =
      harqShiftedGammaProdCDF (fun k ↦ P k * (σ k) ^ 2) 0 x := by
  rw [harqProductGainCDF_eq_tsum hK hP hσ (by norm_num : |(0 : ℝ)| < 1) hδ x,
    tsum_eq_single (0 : Fin K → ℕ)]
  · rw [harqWeight_zero, harqSuccessWeight_zero_corr K hδ, one_mul,
      show harqScale P σ 0 δ = fun k ↦ P k * (σ k) ^ 2 from funext (harqScale_zero_corr P σ hδ)]
  · intro l hl; rw [harqWeight_zero_corr_of_ne_zero hδ hl, zero_mul]

/-- Under independent Rayleigh fading (`ρ = 0`, `1 ≤ δ`, `1 ≤ K`), `p_{out, K} = F_{A_0}(2 ^ R)`. -/
theorem harqOutageProb_zero_corr (hK : 1 ≤ K) (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0)
    (hδ : 1 ≤ δ) (R : ℝ) : harqOutageProb P σ 0 δ R =
      harqShiftedGammaProdCDF (fun k ↦ P k * (σ k) ^ 2) 0 ((2 : ℝ) ^ R) := by
  rw [harqOutageProb_eq_productGainCDF hK hP hσ (by norm_num : |(0 : ℝ)| < 1) hδ R,
    harqProductGainCDF_zero_corr hK hP hσ hδ]

/-! ### Remark 1: Equivalence with HARQ-IR over Independent Nakagami-`m` Fading Channels -/

/-- Spread parameter `(1 + l_k) (1 - ρ^{2(k + δ)}) σ_k²` of the equivalent Nakagami-`m` channel. -/
def harqNakagamiSpread (σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (l : Fin K → ℕ) (k : Fin K) : ℝ :=
  (1 + (l k : ℝ)) * (1 - harqCorrSq ρ δ k) * (σ k) ^ 2

/-- Unfolds `harqNakagamiSpread`. -/
theorem harqNakagamiSpread_def (σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (l : Fin K → ℕ) (k : Fin K) :
    harqNakagamiSpread σ ρ δ l k = (1 + (l k : ℝ)) * (1 - harqCorrSq ρ δ k) * (σ k) ^ 2 := by rfl

/-- `harqNakagamiSpread σ ρ δ l k` is strictly positive for `σ k ≠ 0`, `|ρ| < 1`, `1 ≤ δ`. -/
theorem harqNakagamiSpread_pos {k : Fin K} (hσ : σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ)
    (l : Fin K → ℕ) : 0 < harqNakagamiSpread σ ρ δ l k := by
  rw [harqNakagamiSpread_def]
  have h2 := one_sub_harqCorrSq_pos hρ hδ k; have h3 := sq_pos_of_ne_zero hσ; positivity

/-- Equivalent Nakagami-`m` amplitude law of `|h_{A_l, k}|` with shape `1 + l_k`. -/
def harqNakagamiChannelMeasure (σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (l : Fin K → ℕ) (k : Fin K) :
    Measure ℝ := TauCeti.Probability.nakagamiMeasure (1 + (l k : ℝ)) (harqNakagamiSpread σ ρ δ l k)

/-- Unfolds `harqNakagamiChannelMeasure`. -/
theorem harqNakagamiChannelMeasure_def (σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (l : Fin K → ℕ) (k : Fin K) :
    harqNakagamiChannelMeasure σ ρ δ l k =
      TauCeti.Probability.nakagamiMeasure (1 + (l k : ℝ)) (harqNakagamiSpread σ ρ δ l k) := by rfl

/-- `harqNakagamiChannelMeasure σ ρ δ l k` is a probability measure. -/
theorem isProbabilityMeasure_harqNakagamiChannelMeasure {k : Fin K} (hσ : σ k ≠ 0) (hρ : |ρ| < 1)
    (hδ : 1 ≤ δ) (l : Fin K → ℕ) : IsProbabilityMeasure (harqNakagamiChannelMeasure σ ρ δ l k) := by
  rw [harqNakagamiChannelMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure (by positivity)
    (harqNakagamiSpread_pos hσ hρ hδ l)

/-- Under `harqNakagamiChannelMeasure`, `P_k |h_{A_l, k}|² ~ Gamma(1 + l_k, Ω_k⁻¹)`. -/
theorem harqNakagamiChannelMeasure_map_snr {k : Fin K} (hP : 0 < P k) (hσ : σ k ≠ 0) (hρ : |ρ| < 1)
    (hδ : 1 ≤ δ) (l : Fin K → ℕ) : (harqNakagamiChannelMeasure σ ρ δ l k).map (fun h ↦ P k * h ^ 2)
      = gammaMeasure (1 + (l k : ℝ)) (harqScale P σ ρ δ k)⁻¹ := by
  have hm : 0 < 1 + (l k : ℝ) := by positivity
  rw [harqNakagamiChannelMeasure_def,
    show (fun h : ℝ ↦ P k * h ^ 2) = (fun u : ℝ ↦ P k * u) ∘ (fun h : ℝ ↦ h ^ 2) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop),
    TauCeti.Probability.nakagamiMeasure_map_sq hm (harqNakagamiSpread_pos hσ hρ hδ l),
    TauCeti.Probability.gammaMeasure_map_const_mul hP]
  congr 1; rw [harqNakagamiSpread_def, harqScale_def]
  field_simp [hm.ne', hP.ne', (one_sub_harqCorrSq_pos hρ hδ k).ne', (sq_pos_of_ne_zero hσ).ne']

/-- Product measure of `K` independent Nakagami-`m` channel amplitudes. -/
def harqNakagamiProdMeasure (σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (l : Fin K → ℕ) :
    Measure (Fin K → ℝ) := Measure.pi (fun k ↦ harqNakagamiChannelMeasure σ ρ δ l k)

/-- Unfolds `harqNakagamiProdMeasure`. -/
theorem harqNakagamiProdMeasure_def (σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (l : Fin K → ℕ) :
    harqNakagamiProdMeasure σ ρ δ l =
      Measure.pi (fun k ↦ harqNakagamiChannelMeasure σ ρ δ l k) := by rfl

/-- `harqNakagamiProdMeasure σ ρ δ l` is a probability measure. -/
theorem isProbabilityMeasure_harqNakagamiProdMeasure (hσ : ∀ k, σ k ≠ 0) (hρ : |ρ| < 1)
    (hδ : 1 ≤ δ) (l : Fin K → ℕ) : IsProbabilityMeasure (harqNakagamiProdMeasure σ ρ δ l) := by
  rw [harqNakagamiProdMeasure_def]
  have : ∀ k : Fin K, IsProbabilityMeasure (harqNakagamiChannelMeasure σ ρ δ l k) :=
    fun k ↦ isProbabilityMeasure_harqNakagamiChannelMeasure (hσ k) hρ hδ l
  infer_instance

/-- Pushing `harqNakagamiProdMeasure` forward along the SNR map recovers `harqGammaProdMeasure`. -/
theorem harqNakagamiProdMeasure_map_snr_eq_harqGammaProdMeasure (hP : ∀ k, 0 < P k)
    (hσ : ∀ k, σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ) (l : Fin K → ℕ) :
    (harqNakagamiProdMeasure σ ρ δ l).map (fun h k ↦ P k * (h k) ^ 2) =
      harqGammaProdMeasure (harqScale P σ ρ δ) l := by
  have : ∀ k, SigmaFinite ((harqNakagamiChannelMeasure σ ρ δ l k).map (fun h ↦ P k * h ^ 2)) :=
    fun k ↦ by rw [harqNakagamiChannelMeasure_map_snr (hP k) (hσ k) hρ hδ l]; infer_instance
  rw [harqNakagamiProdMeasure_def, harqGammaProdMeasure_def, Measure.pi_map_pi
    (μ := fun k ↦ harqNakagamiChannelMeasure σ ρ δ l k) (f := fun k (h : ℝ) ↦ P k * h ^ 2)
    (fun k ↦ by fun_prop)]
  congr 1; funext k; exact harqNakagamiChannelMeasure_map_snr (hP k) (hσ k) hρ hδ l

/-- Each `F_{A_l}(2 ^ R)` equals the non-strict outage probability over Nakagami-`m` channels. -/
theorem harqShiftedGammaProdCDF_eq_nakagamiOutageProb (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0)
    (hρ : |ρ| < 1) (hδ : 1 ≤ δ) (l : Fin K → ℕ) (R : ℝ) :
    harqShiftedGammaProdCDF (harqScale P σ ρ δ) l ((2 : ℝ) ^ R) =
      (harqNakagamiProdMeasure σ ρ δ l).real
        {h : Fin K → ℝ | harqProductGain (fun k ↦ P k * (h k) ^ 2) ≤ (2 : ℝ) ^ R} := by
  rw [harqShiftedGammaProdCDF_def,
    ← harqNakagamiProdMeasure_map_snr_eq_harqGammaProdMeasure hP hσ hρ hδ l, measureReal_def,
    measureReal_def, Measure.map_apply (by fun_prop)
      (measurableSet_le measurable_harqProductGain measurable_const)]; rfl

/-- For `1 ≤ K`, `F_{A_l}(2 ^ R)` equals the strict Nakagami-`m` outage probability. -/
theorem harqShiftedGammaProdCDF_eq_nakagamiOutageProb_lt (hK : 1 ≤ K) (hP : ∀ k, 0 < P k)
    (hσ : ∀ k, σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ) (l : Fin K → ℕ) (R : ℝ) :
    harqShiftedGammaProdCDF (harqScale P σ ρ δ) l ((2 : ℝ) ^ R) =
      (harqNakagamiProdMeasure σ ρ δ l).real
        {h : Fin K → ℝ | harqProductGain (fun k ↦ P k * (h k) ^ 2) < (2 : ℝ) ^ R} := by
  have hΩ : ∀ k, 0 < harqScale P σ ρ δ k := fun k ↦ harqScale_pos (hP k) (hσ k) hρ hδ
  have : NullSingletonClass ((harqGammaProdMeasure (harqScale P σ ρ δ) l).map harqProductGain) := by
    rw [harqGammaProdMeasure_map_productGain_eq_withDensity hK hΩ l]; infer_instance
  rw [harqShiftedGammaProdCDF_def, measureReal_def, measureReal_def,
    show {r : Fin K → ℝ | harqProductGain r ≤ (2 : ℝ) ^ R} =
      harqProductGain ⁻¹' Iic ((2 : ℝ) ^ R) from rfl,
    ← Measure.map_apply measurable_harqProductGain measurableSet_Iic, ← measure_Iio_eq_Iic,
    Measure.map_apply measurable_harqProductGain measurableSet_Iio,
    ← harqNakagamiProdMeasure_map_snr_eq_harqGammaProdMeasure hP hσ hρ hδ l,
    Measure.map_apply (by fun_prop) (measurableSet_Iio.preimage measurable_harqProductGain)]; rfl

/-- Remark 1: `harqOutageProb` is a negative-multinomial mixture of Nakagami-`m` outage probs. -/
theorem harqOutageProb_eq_nakagamiOutage_mixture (hK : 1 ≤ K) (hP : ∀ k, 0 < P k)
    (hσ : ∀ k, σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ) (R : ℝ) : harqOutageProb P σ ρ δ R =
      ∑' l : Fin K → ℕ, harqWeight ρ δ l * (harqNakagamiProdMeasure σ ρ δ l).real
        {h : Fin K → ℝ | harqProductGain (fun k ↦ P k * (h k) ^ 2) ≤ (2 : ℝ) ^ R} := by
  rw [harqOutageProb_eq_tsum hK hP hσ hρ hδ R]; congr 1; ext l
  exact congrArg (harqWeight ρ δ l * ·)
    (harqShiftedGammaProdCDF_eq_nakagamiOutageProb hP hσ hρ hδ l R)

end Papers.arxiv_2209_12975

end

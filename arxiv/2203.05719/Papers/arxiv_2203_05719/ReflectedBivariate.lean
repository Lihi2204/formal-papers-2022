module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyong Chol O, Dae Song Choe, Gyong-Dok Rim,
   "Analytical Pricing of 2 Factor Structural PDE model for a Puttable Bond with Credit Risk",
   arXiv:2203.05719 (v1), https://arxiv.org/abs/2203.05719. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.BivariateGaussian.Basic
public import Papers.arxiv_2203_05719.ReflectedLognormal
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Bivariate Normal CDF Identities and Reflected Lognormal Payoff Evaluations

This module evaluates the reflected lognormal expectation operator `reflectedLognormalExpectation`
from `ReflectedLognormal.lean` on indicator payoffs on `(B, ∞)` and `(B, L)`, as well as on the
composite survival-probability payoffs arising at the early redemption date `T₁` in Section 3 of
Hyong-Chol O, Dae-Song Choe, and Gyong-Dok Rim, *Analytical Pricing of 2 Factor Structural PDE model
for a Puttable Bond with Credit Risk* (`arXiv:2203.05719v1`).

## Main declarations

* `Papers.«arxiv-2203.05719».bivariateNormCDF`: standard bivariate normal cumulative distribution
  function `N₂(x, y; ρ)`.
* `Papers.«arxiv-2203.05719».bivariateNormCDF_neg_snd_neg_corr`: sign-reflection identity
  `N₂(α, -β; -ρ) = N(α) - N₂(α, β; ρ)`.
* `Papers.«arxiv-2203.05719».reflectedLognormalExpectation_indicator_Ioi`: evaluation on `(B, ∞)`
  yielding `N(d₁) - (x / B) N(d₂)` from equation `(2.17)`.
* `Papers.«arxiv-2203.05719».reflectedLognormalExpectation_indicator_Ioo`: evaluation on `(B, L)`
  yielding `N(b₁) - N(b₂) - (x / B)(N(\tilde{b}_1) - N(\tilde{b}_2))`.
* `Papers.«arxiv-2203.05719».putBarrierPayoff`,
  `Papers.«arxiv-2203.05719».reflectedLognormalExpectation_putBarrierPayoff`: closed-form bivariate
  normal representation of the bond put option payoff from equation `(3.12)`.
* `Papers.«arxiv-2203.05719».callBarrierPayoff`,
  `Papers.«arxiv-2203.05719».reflectedLognormalExpectation_callBarrierPayoff`: closed-form bivariate
  normal representation of the bond call option payoff from equation `(3.15)`.

## Source correspondence

* Equation `(2.17)` (`main.tex`, lines 209–211):
  `reflectedLognormalExpectation_indicator_Ioi`.
* Equations `(3.6)`–`(3.13)` (`main.tex`, lines 283–324): `putBarrierPayoff` and
  `reflectedLognormalExpectation_putBarrierPayoff`.
* Equations `(3.14)`–`(3.15)` (`main.tex`, lines 345–355): `callBarrierPayoff` and
  `reflectedLognormalExpectation_callBarrierPayoff`.
-/

@[expose] public section

namespace Papers.arxiv_2203_05719

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability

/-- Standard bivariate normal cumulative distribution function `N₂(x, y; ρ)` from equations
`(3.12)` and `(3.15)` of `arXiv:2203.05719v1`. -/
noncomputable def bivariateNormCDF (x y ρ : ℝ) : ℝ :=
  bivariateStdGaussianCDF x y ρ

/-- Definitional equation for `bivariateNormCDF`. -/
theorem bivariateNormCDF_def (x y ρ : ℝ) :
    bivariateNormCDF x y ρ = bivariateStdGaussianCDF x y ρ :=
  rfl

/-- Coordinate symmetry `N₂(x, y; ρ) = N₂(y, x; ρ)`. -/
theorem bivariateNormCDF_symm (x y ρ : ℝ) :
    bivariateNormCDF x y ρ = bivariateNormCDF y x ρ :=
  bivariateStdGaussianCDF_symm x y ρ

/-- Nonnegativity `0 ≤ N₂(x, y; ρ)`. -/
theorem bivariateNormCDF_nonneg (x y ρ : ℝ) :
    0 ≤ bivariateNormCDF x y ρ :=
  bivariateStdGaussianCDF_nonneg x y ρ

/-- Upper bound `N₂(x, y; ρ) ≤ 1`. -/
theorem bivariateNormCDF_le_one (x y ρ : ℝ) :
    bivariateNormCDF x y ρ ≤ 1 :=
  bivariateStdGaussianCDF_le_one x y ρ

/-- Strict positivity `0 < N₂(x, y; ρ)` for `|ρ| < 1`. -/
theorem bivariateNormCDF_pos (x y : ℝ) {ρ : ℝ} (hρ : |ρ| < 1) :
    0 < bivariateNormCDF x y ρ :=
  bivariateStdGaussianCDF_pos x y hρ

/-- Sign-reflection identity `N₂(α, -β; -ρ) = N(α) - N₂(α, β; ρ)` for `|ρ| < 1`. -/
theorem bivariateNormCDF_neg_snd_neg_corr (α β : ℝ) {ρ : ℝ} (hρ : |ρ| < 1) :
    bivariateNormCDF α (-β) (-ρ) = stdNormCDF α - bivariateNormCDF α β ρ := by
  have hnegρ : |-ρ| < 1 := by simpa using hρ
  rw [bivariateNormCDF_def, bivariateNormCDF_def, stdNormCDF_def,
    bivariateStdGaussianCDF_eq_integral_cdf α (-β) hnegρ,
    bivariateStdGaussianCDF_eq_integral_cdf α β hρ]
  have hint1 : IntegrableOn (gaussianPDFReal 0 1) (Iic α) :=
    (integrable_gaussianPDFReal 0 1).integrableOn
  have hint2 : IntegrableOn (fun u : ℝ ↦
      gaussianPDFReal 0 1 u * cdf (gaussianReal 0 1) ((β - ρ * u) / √(1 - ρ ^ 2))) (Iic α) := by
    refine ((integrable_gaussianPDFReal 0 1).mono' ?_ (ae_of_all _ fun u ↦ ?_)).integrableOn
    · exact ((measurable_gaussianPDFReal 0 1).mul
        ((monotone_cdf _).measurable.comp (by fun_prop))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 u),
        abs_of_nonneg (cdf_nonneg _ _)]
      exact mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 1 u) (cdf_le_one _ _)
  have hcongr : (∫ u in Iic α, gaussianPDFReal 0 1 u *
      cdf (gaussianReal 0 1) ((-β - -ρ * u) / √(1 - (-ρ) ^ 2))) =
      ∫ u in Iic α, (gaussianPDFReal 0 1 u -
        gaussianPDFReal 0 1 u * cdf (gaussianReal 0 1) ((β - ρ * u) / √(1 - ρ ^ 2))) := by
    refine setIntegral_congr_fun measurableSet_Iic fun u _ ↦ ?_
    have harg : (-β - -ρ * u) / √(1 - (-ρ) ^ 2) = -((β - ρ * u) / √(1 - ρ ^ 2)) := by
      have hsq : (-ρ) ^ 2 = ρ ^ 2 := neg_sq ρ
      rw [hsq]
      ring
    rw [harg, cdf_gaussianReal_zero_one_neg]
    ring
  rw [hcongr, integral_sub hint1 hint2, integral_Iic_gaussianPDFReal 0 one_ne_zero α,
    ← cdf_gaussianReal_eq 0 one_ne_zero α]

/-- First-argument sign-reflection identity `N₂(-α, β; -ρ) = N(β) - N₂(α, β; ρ)` for `|ρ| < 1`. -/
theorem bivariateNormCDF_neg_fst_neg_corr (α β : ℝ) {ρ : ℝ} (hρ : |ρ| < 1) :
    bivariateNormCDF (-α) β (-ρ) = stdNormCDF β - bivariateNormCDF α β ρ := by
  rw [bivariateNormCDF_symm (-α) β (-ρ), bivariateNormCDF_symm α β ρ]
  exact bivariateNormCDF_neg_snd_neg_corr β α hρ

/-! ### 1. Single-Barrier Indicator Evaluations -/

private theorem gaussianReal_indicator_Ioi_spot {y B τ : ℝ} (hy : 0 < y) (hB : 0 < B) (hτ : 0 < τ) :
    (∫ z : ℝ, (Ioi B).indicator (1 : ℝ → ℝ) (lognormalSpot y τ z) ∂gaussianReal 0 1) =
      stdNormCDF (normDist (y / B) τ) := by
  have hpre : (fun z : ℝ ↦ lognormalSpot y τ z) ⁻¹' Ioi B = Ioi (-normDist (y / B) τ) := by
    ext z
    simp only [mem_preimage, mem_Ioi]
    exact lt_lognormalSpot_iff hy hB hτ z
  have hind : (fun z : ℝ ↦ (Ioi B).indicator (1 : ℝ → ℝ) (lognormalSpot y τ z)) =
      (Ioi (-normDist (y / B) τ)).indicator (1 : ℝ → ℝ) := by
    ext z
    by_cases hz : lognormalSpot y τ z ∈ Ioi B
    · have hz' : z ∈ Ioi (-normDist (y / B) τ) := by rwa [← hpre]
      simp [hz, hz']
    · have hz' : z ∉ Ioi (-normDist (y / B) τ) := by rwa [← hpre]
      simp [hz, hz']
  rw [hind, integral_indicator_one measurableSet_Ioi,
    measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero (-normDist (y / B) τ)]
  simp only [NNReal.coe_one, Real.sqrt_one, zero_sub, neg_neg, div_one]
  rfl

private theorem gaussianReal_indicator_Ioo_spot {y B L τ : ℝ}
    (hy : 0 < y) (hB : 0 < B) (hL : 0 < L) (hBL : B ≤ L) (hτ : 0 < τ) :
    (∫ z : ℝ, (Ioo B L).indicator (1 : ℝ → ℝ) (lognormalSpot y τ z) ∂gaussianReal 0 1) =
      stdNormCDF (normDist (y / B) τ) - stdNormCDF (normDist (y / L) τ) := by
  have hpre : (fun z : ℝ ↦ lognormalSpot y τ z) ⁻¹' Ioo B L =
      Ioo (-normDist (y / B) τ) (-normDist (y / L) τ) := by
    ext z
    simp only [mem_preimage, mem_Ioo]
    exact ⟨fun h ↦ ⟨(lt_lognormalSpot_iff hy hB hτ z).mp h.1,
        (lognormalSpot_lt_iff hy hL hτ z).mp h.2⟩,
      fun h ↦ ⟨(lt_lognormalSpot_iff hy hB hτ z).mpr h.1,
        (lognormalSpot_lt_iff hy hL hτ z).mpr h.2⟩⟩
  have hind : (fun z : ℝ ↦ (Ioo B L).indicator (1 : ℝ → ℝ) (lognormalSpot y τ z)) =
      (Ioo (-normDist (y / B) τ) (-normDist (y / L) τ)).indicator (1 : ℝ → ℝ) := by
    ext z
    by_cases hz : lognormalSpot y τ z ∈ Ioo B L
    · have hz' : z ∈ Ioo (-normDist (y / B) τ) (-normDist (y / L) τ) := by rwa [← hpre]
      simp [hz, hz']
    · have hz' : z ∉ Ioo (-normDist (y / B) τ) (-normDist (y / L) τ) := by rwa [← hpre]
      simp [hz, hz']
  have hab : -normDist (y / B) τ ≤ -normDist (y / L) τ := by
    rw [neg_le_neg_iff, normDist_def, normDist_def]
    refine div_le_div_of_nonneg_right ?_ (sqrt_nonneg τ)
    have hdiv : y / L ≤ y / B := div_le_div_of_nonneg_left hy.le hB hBL
    linarith [log_le_log (div_pos hy hL) hdiv]
  have hnull : (gaussianReal (0 : ℝ) 1) {-normDist (y / L) τ} = 0 :=
    gaussianReal_absolutelyContinuous 0 one_ne_zero (Real.volume_singleton)
  have hae : (Ioo (-normDist (y / B) τ) (-normDist (y / L) τ) : Set ℝ) =ᵐ[gaussianReal 0 1]
      Ioc (-normDist (y / B) τ) (-normDist (y / L) τ) := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (sdiff_eq_empty.mpr Ioo_subset_Ioc_self).subset measure_empty,
      measure_mono_null ?_ hnull⟩
    rintro z ⟨hz1, hz2⟩
    have heq : z = -normDist (y / L) τ := le_antisymm hz1.2 (not_lt.mp fun hlt ↦ hz2 ⟨hz1.1, hlt⟩)
    simp [heq]
  have hdiff : Iic (-normDist (y / L) τ) \ Iic (-normDist (y / B) τ) =
      Ioc (-normDist (y / B) τ) (-normDist (y / L) τ) := by
    ext z
    simp
  rw [hind, integral_indicator_one measurableSet_Ioo, measureReal_congr hae,
    ← hdiff, measureReal_sdiff (Iic_subset_Iic.mpr hab) measurableSet_Iic,
    ← cdf_eq_real, ← cdf_eq_real]
  change stdNormCDF (-normDist (y / L) τ) - stdNormCDF (-normDist (y / B) τ) = _
  rw [stdNormCDF_neg, stdNormCDF_neg]
  ring

/-- Reflected lognormal expectation of the survival indicator `1_{x > B}` from equation `(2.17)`:
`N(d(x / B, τ)) - (x / B) N(d(B / x, τ))`. -/
theorem reflectedLognormalExpectation_indicator_Ioi {B x τ : ℝ}
    (hB : 0 < B) (hx : 0 < x) (hτ : 0 < τ) :
    reflectedLognormalExpectation ((Ioi B).indicator (1 : ℝ → ℝ)) B x τ =
      stdNormCDF (normDist (x / B) τ) - (x / B) * stdNormCDF (normDist (B / x) τ) := by
  rw [reflectedLognormalExpectation_def, gaussianReal_indicator_Ioi_spot hx hB hτ,
    gaussianReal_indicator_Ioi_spot (div_pos (sq_pos_of_pos hB) hx) hB hτ]
  have hdiv : B ^ 2 / x / B = B / x := by
    field_simp [hB.ne', hx.ne']
  rw [hdiv]

/-- Reflected lognormal expectation of the corridor indicator `1_{B < x < L}` from equation
`(3.12)`: `N(d(x / B, τ)) - N(d(x / L, τ)) - (x / B) (N(d(B / x, τ)) - N(d(B^2 / (L x), τ)))`. -/
theorem reflectedLognormalExpectation_indicator_Ioo {B L x τ : ℝ}
    (hB : 0 < B) (hBL : B < L) (hx : 0 < x) (hτ : 0 < τ) :
    reflectedLognormalExpectation ((Ioo B L).indicator (1 : ℝ → ℝ)) B x τ =
      stdNormCDF (normDist (x / B) τ) - stdNormCDF (normDist (x / L) τ) -
        (x / B) * (stdNormCDF (normDist (B / x) τ) -
          stdNormCDF (normDist (B ^ 2 / (L * x)) τ)) := by
  have hL : 0 < L := hB.trans hBL
  rw [reflectedLognormalExpectation_def, gaussianReal_indicator_Ioo_spot hx hB hL hBL.le hτ,
    gaussianReal_indicator_Ioo_spot (div_pos (sq_pos_of_pos hB) hx) hB hL hBL.le hτ]
  have hdiv1 : B ^ 2 / x / B = B / x := by field_simp [hB.ne', hx.ne']
  have hdiv2 : B ^ 2 / x / L = B ^ 2 / (L * x) := by field_simp [hL.ne', hx.ne']
  rw [hdiv1, hdiv2]

/-! ### 2. Gaussian-CDF Expectations Against Lognormal Spots -/

private theorem abs_sqrt_div_add_lt_one {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) :
    |√(τ₁ / (τ₁ + τ₂))| < 1 := by
  have hpos : 0 < √(τ₁ / (τ₁ + τ₂)) := sqrt_pos.mpr (div_pos hτ₁ (by linarith))
  rw [abs_of_pos hpos, ← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by positivity) ((div_lt_one (by linarith)).mpr (by linarith))

private theorem one_sub_sq_sqrt_div_add {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) :
    1 - (√(τ₁ / (τ₁ + τ₂))) ^ 2 = τ₂ / (τ₁ + τ₂) := by
  rw [sq_sqrt (by positivity)]
  field_simp [(by linarith : τ₁ + τ₂ ≠ 0)]
  ring

private theorem normDist_lognormalSpot_div_eq {y K τ₁ τ₂ z : ℝ}
    (hy : 0 < y) (hK : 0 < K) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) :
    normDist (lognormalSpot y τ₁ z / K) τ₂ =
      (normDist (y / K) (τ₁ + τ₂) - (-√(τ₁ / (τ₁ + τ₂))) * z) /
        √(1 - (-√(τ₁ / (τ₁ + τ₂))) ^ 2) := by
  have hτ : 0 < τ₁ + τ₂ := by linarith
  have hsq_sum : √(τ₁ + τ₂) ≠ 0 := (sqrt_pos.mpr hτ).ne'
  have hsq2 : √τ₂ ≠ 0 := (sqrt_pos.mpr hτ₂).ne'
  have hneg_sq : (-√(τ₁ / (τ₁ + τ₂))) ^ 2 = (√(τ₁ / (τ₁ + τ₂))) ^ 2 := neg_sq _
  rw [hneg_sq, one_sub_sq_sqrt_div_add hτ₁ hτ₂, Real.sqrt_div hτ₁.le, Real.sqrt_div hτ₂.le,
    normDist_def, normDist_def, lognormalSpot_def, mul_div_right_comm,
    log_mul (div_pos hy hK).ne' (exp_pos _).ne', log_exp]
  field_simp [hsq_sum, hsq2]
  ring

private theorem normDist_div_lognormalSpot_eq {y B τ₁ τ₂ w : ℝ}
    (hy : 0 < y) (hB : 0 < B) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) :
    normDist (B / lognormalSpot (y * exp τ₁) τ₁ w) τ₂ =
      (normDist (B / y) (τ₁ + τ₂) - √(τ₁ / (τ₁ + τ₂)) * w) /
        √(1 - (√(τ₁ / (τ₁ + τ₂))) ^ 2) := by
  have hτ : 0 < τ₁ + τ₂ := by linarith
  have hsq_sum : √(τ₁ + τ₂) ≠ 0 := (sqrt_pos.mpr hτ).ne'
  have hsq2 : √τ₂ ≠ 0 := (sqrt_pos.mpr hτ₂).ne'
  have hspot : lognormalSpot (y * exp τ₁) τ₁ w = y * exp (τ₁ / 2 + √τ₁ * w) := by
    rw [lognormalSpot_def, mul_assoc, ← exp_add]
    congr 2
    ring
  rw [one_sub_sq_sqrt_div_add hτ₁ hτ₂, Real.sqrt_div hτ₁.le, Real.sqrt_div hτ₂.le,
    normDist_def, normDist_def, hspot, ← div_div,
    log_div (div_pos hB hy).ne' (exp_pos _).ne', log_exp]
  field_simp [hsq_sum, hsq2]
  ring

private theorem integrable_gaussianPDFReal_mul_stdNormCDF (g : ℝ → ℝ) (hg : Measurable g) :
    Integrable (fun z : ℝ ↦ gaussianPDFReal 0 1 z * stdNormCDF (g z)) volume := by
  refine (integrable_gaussianPDFReal 0 1).mono' ?_ (ae_of_all _ fun z ↦ ?_)
  · exact ((measurable_gaussianPDFReal 0 1).mul
      ((monotone_cdf _).measurable.comp hg)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 z),
      abs_of_nonneg (stdNormCDF_pos _).le]
    exact mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 1 z) (stdNormCDF_lt_one _).le

private theorem integrable_gaussianPDFReal_mul_spot_mul_stdNormCDF
    {y B τ₁ : ℝ} (hy : 0 < y) (hB : 0 < B) (hτ₁ : 0 < τ₁) (g : ℝ → ℝ) (hg : Measurable g) :
    Integrable (fun z : ℝ ↦
      gaussianPDFReal 0 1 z * (lognormalSpot y τ₁ z / B) * stdNormCDF (g z)) volume := by
  have hshift : Integrable (fun z : ℝ ↦ (y / B) * gaussianPDFReal (√τ₁) 1 z) volume :=
    (integrable_gaussianPDFReal (√τ₁) 1).const_mul (y / B)
  refine hshift.mono' ?_ (ae_of_all _ fun z ↦ ?_)
  · have hm1 : Measurable (fun z : ℝ ↦ lognormalSpot y τ₁ z / B) := by
      simp only [lognormalSpot_def]
      fun_prop
    exact (((measurable_gaussianPDFReal 0 1).mul hm1).mul
      ((monotone_cdf _).measurable.comp hg)).aestronglyMeasurable
  · have hpdf : gaussianPDFReal 0 1 z * (lognormalSpot y τ₁ z / B) =
        (y / B) * gaussianPDFReal (√τ₁) 1 z := by
      rw [gaussianPDFReal_zero_one, gaussianPDFReal_eq_gaussianPDFReal_zero_one,
        gaussianPDFReal_zero_one, lognormalSpot_def]
      simp only [NNReal.coe_one, Real.sqrt_one, div_one]
      have hexp : exp (-z ^ 2 / 2) * exp (-τ₁ / 2 + √τ₁ * z) = exp (-(z - √τ₁) ^ 2 / 2) := by
        rw [← exp_add]
        congr 1
        ring_nf
        rw [sq_sqrt hτ₁.le]
      calc (√(2 * π))⁻¹ * exp (-(z ^ 2 / 2)) * (y * exp (-τ₁ / 2 + √τ₁ * z) / B)
          = (y / B) * ((√(2 * π))⁻¹ * (exp (-z ^ 2 / 2) * exp (-τ₁ / 2 + √τ₁ * z))) := by
            ring_nf
        _ = (y / B) * ((√(2 * π))⁻¹ * exp (-((z - √τ₁) ^ 2 / 2))) := by rw [hexp]; ring_nf
    have hnonneg : 0 ≤ (y / B) * gaussianPDFReal (√τ₁) 1 z :=
      mul_nonneg (div_pos hy hB).le (gaussianPDFReal_nonneg _ _ z)
    rw [Real.norm_eq_abs, abs_mul, hpdf, abs_of_nonneg hnonneg,
      abs_of_nonneg (stdNormCDF_pos _).le]
    exact mul_le_of_le_one_right hnonneg (stdNormCDF_lt_one _).le

/-- Lower-tail Gaussian expectation of `N(d(lognormalSpot y τ₁ z / K, τ₂))` over `(-∞, α]`. -/
theorem integral_Iic_gaussianReal_mul_stdNormCDF_normDist {y K τ₁ τ₂ : ℝ}
    (hy : 0 < y) (hK : 0 < K) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (α : ℝ) :
    (∫ z in Iic α, gaussianPDFReal 0 1 z *
      stdNormCDF (normDist (lognormalSpot y τ₁ z / K) τ₂)) =
      bivariateNormCDF α (normDist (y / K) (τ₁ + τ₂)) (-√(τ₁ / (τ₁ + τ₂))) := by
  have hδ : |-√(τ₁ / (τ₁ + τ₂))| < 1 := by
    rw [abs_neg]
    exact abs_sqrt_div_add_lt_one hτ₁ hτ₂
  rw [bivariateNormCDF_def,
    bivariateStdGaussianCDF_eq_integral_cdf α (normDist (y / K) (τ₁ + τ₂)) hδ]
  refine setIntegral_congr_fun measurableSet_Iic fun z _ ↦ ?_
  rw [stdNormCDF_def, normDist_lognormalSpot_div_eq hy hK hτ₁ hτ₂]

/-- Upper-tail Gaussian expectation of `N(d(lognormalSpot y τ₁ z / K, τ₂))` over `(α, ∞)`. -/
theorem integral_Ioi_gaussianReal_mul_stdNormCDF_normDist {y K τ₁ τ₂ : ℝ}
    (hy : 0 < y) (hK : 0 < K) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (α : ℝ) :
    (∫ z in Ioi α, gaussianPDFReal 0 1 z *
      stdNormCDF (normDist (lognormalSpot y τ₁ z / K) τ₂)) =
      bivariateNormCDF (-α) (normDist (y / K) (τ₁ + τ₂)) (√(τ₁ / (τ₁ + τ₂))) := by
  have hδ : |√(τ₁ / (τ₁ + τ₂))| < 1 := abs_sqrt_div_add_lt_one hτ₁ hτ₂
  let f : ℝ → ℝ := fun z ↦
    gaussianPDFReal 0 1 z * stdNormCDF (normDist (lognormalSpot y τ₁ z / K) τ₂)
  have h1 : (∫ z in Ioi α, f z) = ∫ z in Ici α, f z :=
    setIntegral_congr_set Ioi_ae_eq_Ici
  have h2 : (∫ z in Ici α, f z) = ∫ u in Iic (-α), f (-u) := by
    rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Iic,
      ← integral_neg_eq_self (fun z ↦ (Ici α).indicator f z)]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    by_cases hu : u ≤ -α
    · have hu1 : -u ∈ Ici α := by simp [mem_Ici]; linarith
      have hu2 : u ∈ Iic (-α) := hu
      simp [hu1, hu2]
    · have hu1 : -u ∉ Ici α := by simp [mem_Ici]; linarith
      have hu2 : u ∉ Iic (-α) := hu
      simp [hu1, hu2]
  rw [h1, h2, bivariateNormCDF_def,
    bivariateStdGaussianCDF_eq_integral_cdf (-α) (normDist (y / K) (τ₁ + τ₂)) hδ]
  refine setIntegral_congr_fun measurableSet_Iic fun u _ ↦ ?_
  dsimp [f]
  have hpdf : gaussianPDFReal 0 1 (-u) = gaussianPDFReal 0 1 u := by
    simp [gaussianPDFReal_zero_one]
  rw [hpdf, stdNormCDF_def, normDist_lognormalSpot_div_eq hy hK hτ₁ hτ₂]
  simp only [neg_sq]
  congr 3
  ring

/-- Interval Gaussian expectation of `N(d(lognormalSpot y τ₁ z / K, τ₂))` over `(α₁, α₂)` for
`α₁ ≤ α₂`. -/
theorem integral_Ioo_gaussianReal_mul_stdNormCDF_normDist {y K τ₁ τ₂ α₁ α₂ : ℝ}
    (hy : 0 < y) (hK : 0 < K) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hα : α₁ ≤ α₂) :
    (∫ z in Ioo α₁ α₂, gaussianPDFReal 0 1 z *
      stdNormCDF (normDist (lognormalSpot y τ₁ z / K) τ₂)) =
      bivariateNormCDF α₂ (normDist (y / K) (τ₁ + τ₂)) (-√(τ₁ / (τ₁ + τ₂))) -
        bivariateNormCDF α₁ (normDist (y / K) (τ₁ + τ₂)) (-√(τ₁ / (τ₁ + τ₂))) := by
  let g : ℝ → ℝ := fun z ↦ normDist (lognormalSpot y τ₁ z / K) τ₂
  have hg : Measurable g := by
    simp only [g, normDist_def, lognormalSpot_def]
    fun_prop
  have hint := integrable_gaussianPDFReal_mul_stdNormCDF g hg
  have hdiff : Iic α₂ \ Iic α₁ = Ioc α₁ α₂ := by ext z; simp
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← hdiff,
    setIntegral_sdiff measurableSet_Iic hint.integrableOn (Iic_subset_Iic.mpr hα),
    integral_Iic_gaussianReal_mul_stdNormCDF_normDist hy hK hτ₁ hτ₂ α₂,
    integral_Iic_gaussianReal_mul_stdNormCDF_normDist hy hK hτ₁ hτ₂ α₁]

/-- Lower-tail spot-weighted Gaussian expectation over `(-∞, α]`. -/
theorem integral_Iic_gaussianReal_mul_spot_mul_stdNormCDF_normDist {y B τ₁ τ₂ : ℝ}
    (hy : 0 < y) (hB : 0 < B) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (α : ℝ) :
    (∫ z in Iic α, gaussianPDFReal 0 1 z * (lognormalSpot y τ₁ z / B) *
      stdNormCDF (normDist (B / lognormalSpot y τ₁ z) τ₂)) =
      (y / B) * bivariateNormCDF (α - √τ₁) (normDist (B / y) (τ₁ + τ₂))
        (√(τ₁ / (τ₁ + τ₂))) := by
  have hδ : |√(τ₁ / (τ₁ + τ₂))| < 1 := abs_sqrt_div_add_lt_one hτ₁ hτ₂
  let f : ℝ → ℝ := fun z ↦
    gaussianPDFReal 0 1 z * (lognormalSpot y τ₁ z / B) *
      stdNormCDF (normDist (B / lognormalSpot y τ₁ z) τ₂)
  have hshift : (∫ z in Iic α, f z) = ∫ w in Iic (α - √τ₁), f (w + √τ₁) := by
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic,
      ← integral_add_right_eq_self (fun z ↦ (Iic α).indicator f z) (√τ₁)]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    by_cases hw : w ≤ α - √τ₁
    · have hw1 : w + √τ₁ ∈ Iic α := by simp [mem_Iic]; linarith
      have hw2 : w ∈ Iic (α - √τ₁) := hw
      simp [hw1, hw2]
    · have hw1 : w + √τ₁ ∉ Iic α := by simp [mem_Iic]; linarith
      have hw2 : w ∉ Iic (α - √τ₁) := hw
      simp [hw1, hw2]
  rw [hshift, bivariateNormCDF_def,
    bivariateStdGaussianCDF_eq_integral_cdf (α - √τ₁) (normDist (B / y) (τ₁ + τ₂)) hδ,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Iic fun w _ ↦ ?_
  dsimp [f]
  have hspot : lognormalSpot y τ₁ (w + √τ₁) = lognormalSpot (y * exp τ₁) τ₁ w := by
    rw [lognormalSpot_def, lognormalSpot_def, mul_assoc, ← exp_add]
    congr 2
    ring_nf
    rw [sq_sqrt hτ₁.le]
    ring
  have hpdf : gaussianPDFReal 0 1 (w + √τ₁) * (lognormalSpot (y * exp τ₁) τ₁ w / B) =
      (y / B) * gaussianPDFReal 0 1 w := by
    rw [gaussianPDFReal_zero_one, gaussianPDFReal_zero_one, lognormalSpot_def]
    have hexp : exp (-(w + √τ₁) ^ 2 / 2) * exp (τ₁ + (-τ₁ / 2 + √τ₁ * w)) =
        exp (-w ^ 2 / 2) := by
      rw [← exp_add]
      congr 1
      ring_nf
      rw [sq_sqrt hτ₁.le]
      ring
    calc (√(2 * π))⁻¹ * exp (-((w + √τ₁) ^ 2 / 2)) *
          (y * exp τ₁ * exp (-τ₁ / 2 + √τ₁ * w) / B)
        = (y / B) * ((√(2 * π))⁻¹ *
            (exp (-(w + √τ₁) ^ 2 / 2) * (exp τ₁ * exp (-τ₁ / 2 + √τ₁ * w)))) := by ring_nf
      _ = (y / B) * ((√(2 * π))⁻¹ *
            (exp (-(w + √τ₁) ^ 2 / 2) * exp (τ₁ + (-τ₁ / 2 + √τ₁ * w)))) := by rw [← exp_add]
      _ = (y / B) * ((√(2 * π))⁻¹ * exp (-(w ^ 2 / 2))) := by rw [hexp]; ring_nf
  rw [hspot, ← mul_assoc, hpdf, mul_assoc, stdNormCDF_def,
    normDist_div_lognormalSpot_eq hy hB hτ₁ hτ₂, mul_assoc]

/-- Upper-tail spot-weighted Gaussian expectation over `(α, ∞)`. -/
theorem integral_Ioi_gaussianReal_mul_spot_mul_stdNormCDF_normDist {y B τ₁ τ₂ : ℝ}
    (hy : 0 < y) (hB : 0 < B) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (α : ℝ) :
    (∫ z in Ioi α, gaussianPDFReal 0 1 z * (lognormalSpot y τ₁ z / B) *
      stdNormCDF (normDist (B / lognormalSpot y τ₁ z) τ₂)) =
      (y / B) * bivariateNormCDF (-(α - √τ₁)) (normDist (B / y) (τ₁ + τ₂))
        (-√(τ₁ / (τ₁ + τ₂))) := by
  have hnegδ : |-√(τ₁ / (τ₁ + τ₂))| < 1 := by
    rw [abs_neg]
    exact abs_sqrt_div_add_lt_one hτ₁ hτ₂
  let f : ℝ → ℝ := fun z ↦
    gaussianPDFReal 0 1 z * (lognormalSpot y τ₁ z / B) *
      stdNormCDF (normDist (B / lognormalSpot y τ₁ z) τ₂)
  have h1 : (∫ z in Ioi α, f z) = ∫ z in Ici α, f z :=
    setIntegral_congr_set Ioi_ae_eq_Ici
  have h2 : (∫ z in Ici α, f z) = ∫ u in Iic (-(α - √τ₁)), f (-u + √τ₁) := by
    rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Iic,
      ← integral_add_right_eq_self (fun z ↦ (Ici α).indicator f z) (√τ₁),
      ← integral_neg_eq_self (fun w ↦ (Ici α).indicator f (w + √τ₁))]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    by_cases hu : u ≤ -(α - √τ₁)
    · have hu1 : -u + √τ₁ ∈ Ici α := by simp [mem_Ici]; linarith
      have hu2 : u ∈ Iic (√τ₁ - α) := by simp [mem_Iic]; linarith
      simp [hu1, hu2]
    · have hu1 : -u + √τ₁ ∉ Ici α := by simp [mem_Ici]; linarith
      have hu2 : u ∉ Iic (√τ₁ - α) := by simp [mem_Iic]; linarith
      simp [hu1, hu2]
  rw [h1, h2, bivariateNormCDF_def,
    bivariateStdGaussianCDF_eq_integral_cdf (-(α - √τ₁)) (normDist (B / y) (τ₁ + τ₂)) hnegδ,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Iic fun u _ ↦ ?_
  dsimp [f]
  have hspot : lognormalSpot y τ₁ (-u + √τ₁) = lognormalSpot (y * exp τ₁) τ₁ (-u) := by
    rw [lognormalSpot_def, lognormalSpot_def, mul_assoc, ← exp_add]
    congr 2
    ring_nf
    rw [sq_sqrt hτ₁.le]
    ring
  have hpdf : gaussianPDFReal 0 1 (-u + √τ₁) * (lognormalSpot (y * exp τ₁) τ₁ (-u) / B) =
      (y / B) * gaussianPDFReal 0 1 u := by
    rw [gaussianPDFReal_zero_one, gaussianPDFReal_zero_one, lognormalSpot_def]
    have hexp : exp (-(-u + √τ₁) ^ 2 / 2) * exp (τ₁ + (-τ₁ / 2 + √τ₁ * -u)) =
        exp (-u ^ 2 / 2) := by
      rw [← exp_add]
      congr 1
      ring_nf
      rw [sq_sqrt hτ₁.le]
      ring
    calc (√(2 * π))⁻¹ * exp (-((-u + √τ₁) ^ 2 / 2)) *
          (y * exp τ₁ * exp (-τ₁ / 2 + √τ₁ * -u) / B)
        = (y / B) * ((√(2 * π))⁻¹ *
            (exp (-(-u + √τ₁) ^ 2 / 2) * (exp τ₁ * exp (-τ₁ / 2 + √τ₁ * -u)))) := by ring_nf
      _ = (y / B) * ((√(2 * π))⁻¹ *
            (exp (-(-u + √τ₁) ^ 2 / 2) * exp (τ₁ + (-τ₁ / 2 + √τ₁ * -u)))) := by rw [← exp_add]
      _ = (y / B) * ((√(2 * π))⁻¹ * exp (-(u ^ 2 / 2))) := by rw [hexp]; ring_nf
  rw [hspot, ← mul_assoc, hpdf, mul_assoc, stdNormCDF_def,
    normDist_div_lognormalSpot_eq hy hB hτ₁ hτ₂, mul_assoc]
  simp only [neg_sq]
  congr 4
  ring

/-- Interval spot-weighted Gaussian expectation over `(α₁, α₂)` for `α₁ ≤ α₂`. -/
theorem integral_Ioo_gaussianReal_mul_spot_mul_stdNormCDF_normDist {y B τ₁ τ₂ α₁ α₂ : ℝ}
    (hy : 0 < y) (hB : 0 < B) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hα : α₁ ≤ α₂) :
    (∫ z in Ioo α₁ α₂, gaussianPDFReal 0 1 z * (lognormalSpot y τ₁ z / B) *
      stdNormCDF (normDist (B / lognormalSpot y τ₁ z) τ₂)) =
      (y / B) * (bivariateNormCDF (α₂ - √τ₁) (normDist (B / y) (τ₁ + τ₂))
        (√(τ₁ / (τ₁ + τ₂))) -
        bivariateNormCDF (α₁ - √τ₁) (normDist (B / y) (τ₁ + τ₂))
          (√(τ₁ / (τ₁ + τ₂)))) := by
  let g : ℝ → ℝ := fun z ↦ normDist (B / lognormalSpot y τ₁ z) τ₂
  have hg : Measurable g := by
    simp only [g, normDist_def, lognormalSpot_def]
    fun_prop
  have hint := integrable_gaussianPDFReal_mul_spot_mul_stdNormCDF hy hB hτ₁ g hg
  have hdiff : Iic α₂ \ Iic α₁ = Ioc α₁ α₂ := by ext z; simp
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← hdiff,
    setIntegral_sdiff measurableSet_Iic hint.integrableOn (Iic_subset_Iic.mpr hα),
    integral_Iic_gaussianReal_mul_spot_mul_stdNormCDF_normDist hy hB hτ₁ hτ₂ α₂,
    integral_Iic_gaussianReal_mul_spot_mul_stdNormCDF_normDist hy hB hτ₁ hτ₂ α₁,
    mul_sub]

/-! ### 3. Closed-Form Put and Call Barrier Payoff Evaluations -/

/-- Normalized bond put option payoff at early redemption date `T₁` from equations `(3.6)` and
`(3.9)` of `arXiv:2203.05719v1`:
`1_{B < y < L} * (E - R - (1 - R) * (N(d(y / B, τ₂)) - (y / B) N(d(B / y, τ₂))))`. -/
noncomputable def putBarrierPayoff (B L E R τ₂ y : ℝ) : ℝ :=
  (Ioo B L).indicator (fun w ↦
    E - R - (1 - R) * (stdNormCDF (normDist (w / B) τ₂) -
      (w / B) * stdNormCDF (normDist (B / w) τ₂))) y

/-- Definitional equation for `putBarrierPayoff`. -/
theorem putBarrierPayoff_def (B L E R τ₂ y : ℝ) :
    putBarrierPayoff B L E R τ₂ y =
      (Ioo B L).indicator (fun w ↦
        E - R - (1 - R) * (stdNormCDF (normDist (w / B) τ₂) -
          (w / B) * stdNormCDF (normDist (B / w) τ₂))) y :=
  rfl

/-- Normalized bond call option payoff at early redemption date `T₁` from equation `(3.14)` of
`arXiv:2203.05719v1`:
`1_{y > L} * (R - E + (1 - R) * (N(d(y / B, τ₂)) - (y / B) N(d(B / y, τ₂))))`. -/
noncomputable def callBarrierPayoff (L B E R τ₂ y : ℝ) : ℝ :=
  (Ioi L).indicator (fun w ↦
    R - E + (1 - R) * (stdNormCDF (normDist (w / B) τ₂) -
      (w / B) * stdNormCDF (normDist (B / w) τ₂))) y

/-- Definitional equation for `callBarrierPayoff`. -/
theorem callBarrierPayoff_def (L B E R τ₂ y : ℝ) :
    callBarrierPayoff L B E R τ₂ y =
      (Ioi L).indicator (fun w ↦
        R - E + (1 - R) * (stdNormCDF (normDist (w / B) τ₂) -
          (w / B) * stdNormCDF (normDist (B / w) τ₂))) y :=
  rfl

private theorem normDist_inv_shift {u τ : ℝ} (hτ : 0 < τ) :
    -normDist u τ - √τ = normDist u⁻¹ τ :=
  (normDist_inv u hτ).symm

private theorem gaussianReal_put_spot {y B L E R τ₁ τ₂ : ℝ}
    (hy : 0 < y) (hB : 0 < B) (hBL : B < L) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) :
    (∫ z : ℝ, putBarrierPayoff B L E R τ₂ (lognormalSpot y τ₁ z) ∂gaussianReal 0 1) =
      (E - R) * (stdNormCDF (normDist (y / B) τ₁) - stdNormCDF (normDist (y / L) τ₁)) -
        (1 - R) * (bivariateNormCDF (normDist (y / B) (τ₁ + τ₂)) (normDist (y / B) τ₁)
            (√(τ₁ / (τ₁ + τ₂))) -
          bivariateNormCDF (normDist (y / B) (τ₁ + τ₂)) (normDist (y / L) τ₁)
            (√(τ₁ / (τ₁ + τ₂)))) +
        (1 - R) * (y / B) *
          (bivariateNormCDF (normDist (B / y) (τ₁ + τ₂)) (-normDist (B / y) τ₁)
              (-√(τ₁ / (τ₁ + τ₂))) -
            bivariateNormCDF (normDist (B / y) (τ₁ + τ₂)) (-normDist (L / y) τ₁)
              (-√(τ₁ / (τ₁ + τ₂)))) := by
  have hL : 0 < L := hB.trans hBL
  have hδ : |√(τ₁ / (τ₁ + τ₂))| < 1 := abs_sqrt_div_add_lt_one hτ₁ hτ₂
  let α₁ : ℝ := -normDist (y / B) τ₁
  let α₂ : ℝ := -normDist (y / L) τ₁
  have hα : α₁ ≤ α₂ := by
    dsimp [α₁, α₂]
    rw [neg_le_neg_iff, normDist_def, normDist_def]
    refine div_le_div_of_nonneg_right ?_ (sqrt_nonneg τ₁)
    linarith [log_le_log (div_pos hy hL) (div_le_div_of_nonneg_left hy.le hB hBL.le)]
  have hpre : (fun z : ℝ ↦ lognormalSpot y τ₁ z) ⁻¹' Ioo B L = Ioo α₁ α₂ := by
    ext z
    simp only [mem_preimage, mem_Ioo, α₁, α₂]
    exact ⟨fun h ↦ ⟨(lt_lognormalSpot_iff hy hB hτ₁ z).mp h.1,
        (lognormalSpot_lt_iff hy hL hτ₁ z).mp h.2⟩,
      fun h ↦ ⟨(lt_lognormalSpot_iff hy hB hτ₁ z).mpr h.1,
        (lognormalSpot_lt_iff hy hL hτ₁ z).mpr h.2⟩⟩
  let g₁ : ℝ → ℝ := fun z ↦ gaussianPDFReal 0 1 z * (E - R)
  let g₂ : ℝ → ℝ := fun z ↦
    gaussianPDFReal 0 1 z * stdNormCDF (normDist (lognormalSpot y τ₁ z / B) τ₂)
  let g₃ : ℝ → ℝ := fun z ↦
    gaussianPDFReal 0 1 z * (lognormalSpot y τ₁ z / B) *
      stdNormCDF (normDist (B / lognormalSpot y τ₁ z) τ₂)
  have hg₁ : Integrable g₁ volume := (integrable_gaussianPDFReal 0 1).mul_const (E - R)
  have hg₂ : Integrable g₂ volume := integrable_gaussianPDFReal_mul_stdNormCDF _ (by
    simp only [normDist_def, lognormalSpot_def]; fun_prop)
  have hg₃ : Integrable g₃ volume :=
    integrable_gaussianPDFReal_mul_spot_mul_stdNormCDF hy hB hτ₁ _ (by
      simp only [normDist_def, lognormalSpot_def]; fun_prop)
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hcongr : (∫ z : ℝ, gaussianPDFReal 0 1 z •
      putBarrierPayoff B L E R τ₂ (lognormalSpot y τ₁ z)) =
      ∫ z in Ioo α₁ α₂, (g₁ z - (1 - R) * g₂ z + (1 - R) * g₃ z) := by
    rw [← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    by_cases hz : lognormalSpot y τ₁ z ∈ Ioo B L
    · have hz' : z ∈ Ioo α₁ α₂ := by rwa [← hpre]
      simp only [putBarrierPayoff_def, indicator_of_mem hz, indicator_of_mem hz',
        smul_eq_mul, g₁, g₂, g₃]
      ring
    · have hz' : z ∉ Ioo α₁ α₂ := by rwa [← hpre]
      simp [putBarrierPayoff_def, indicator_of_notMem hz, indicator_of_notMem hz']
  have hint_g₁ : (∫ z in Ioo α₁ α₂, g₁ z) =
      (E - R) * (stdNormCDF (normDist (y / B) τ₁) - stdNormCDF (normDist (y / L) τ₁)) := by
    dsimp [g₁]
    have hdiff : Iic α₂ \ Iic α₁ = Ioc α₁ α₂ := by ext z; simp
    rw [integral_mul_const, setIntegral_congr_set Ioo_ae_eq_Ioc, ← hdiff,
      setIntegral_sdiff measurableSet_Iic (integrable_gaussianPDFReal 0 1).integrableOn
        (Iic_subset_Iic.mpr hα),
      integral_Iic_gaussianPDFReal 0 one_ne_zero α₂,
      integral_Iic_gaussianPDFReal 0 one_ne_zero α₁,
      ← cdf_gaussianReal_eq 0 one_ne_zero α₂, ← cdf_gaussianReal_eq 0 one_ne_zero α₁,
      ← stdNormCDF_def, ← stdNormCDF_def]
    dsimp [α₁, α₂]
    rw [stdNormCDF_neg, stdNormCDF_neg]
    ring
  have hint_g₂ : (∫ z in Ioo α₁ α₂, g₂ z) =
      bivariateNormCDF (normDist (y / B) (τ₁ + τ₂)) (normDist (y / B) τ₁)
          (√(τ₁ / (τ₁ + τ₂))) -
        bivariateNormCDF (normDist (y / B) (τ₁ + τ₂)) (normDist (y / L) τ₁)
          (√(τ₁ / (τ₁ + τ₂))) := by
    dsimp [g₂]
    rw [integral_Ioo_gaussianReal_mul_stdNormCDF_normDist hy hB hτ₁ hτ₂ hα]
    dsimp [α₁, α₂]
    rw [bivariateNormCDF_neg_fst_neg_corr (normDist (y / L) τ₁) _ hδ,
      bivariateNormCDF_neg_fst_neg_corr (normDist (y / B) τ₁) _ hδ,
      bivariateNormCDF_symm (normDist (y / L) τ₁) _ _,
      bivariateNormCDF_symm (normDist (y / B) τ₁) _ _]
    ring
  have hint_g₃ : (∫ z in Ioo α₁ α₂, g₃ z) =
      (y / B) * (bivariateNormCDF (normDist (B / y) (τ₁ + τ₂)) (-normDist (B / y) τ₁)
          (-√(τ₁ / (τ₁ + τ₂))) -
        bivariateNormCDF (normDist (B / y) (τ₁ + τ₂)) (-normDist (L / y) τ₁)
          (-√(τ₁ / (τ₁ + τ₂)))) := by
    dsimp [g₃]
    rw [integral_Ioo_gaussianReal_mul_spot_mul_stdNormCDF_normDist hy hB hτ₁ hτ₂ hα]
    have hs1 : α₁ - √τ₁ = normDist (B / y) τ₁ := by
      dsimp [α₁]
      rw [normDist_inv_shift hτ₁, inv_div]
    have hs2 : α₂ - √τ₁ = normDist (L / y) τ₁ := by
      dsimp [α₂]
      rw [normDist_inv_shift hτ₁, inv_div]
    rw [hs1, hs2,
      bivariateNormCDF_neg_snd_neg_corr (normDist (B / y) (τ₁ + τ₂)) (normDist (B / y) τ₁) hδ,
      bivariateNormCDF_neg_snd_neg_corr (normDist (B / y) (τ₁ + τ₂)) (normDist (L / y) τ₁) hδ,
      bivariateNormCDF_symm (normDist (L / y) τ₁) (normDist (B / y) (τ₁ + τ₂)) _,
      bivariateNormCDF_symm (normDist (B / y) τ₁) (normDist (B / y) (τ₁ + τ₂)) _]
    ring
  have hsplit : (∫ z in Ioo α₁ α₂, (g₁ z - (1 - R) * g₂ z + (1 - R) * g₃ z)) =
      (∫ z in Ioo α₁ α₂, g₁ z) - (1 - R) * (∫ z in Ioo α₁ α₂, g₂ z) +
        (1 - R) * (∫ z in Ioo α₁ α₂, g₃ z) := by
    rw [integral_add (f := fun z ↦ g₁ z - (1 - R) * g₂ z) (g := fun z ↦ (1 - R) * g₃ z)
        (hg₁.sub (hg₂.const_mul (1 - R))).integrableOn (hg₃.const_mul (1 - R)).integrableOn,
      integral_sub (f := g₁) (g := fun z ↦ (1 - R) * g₂ z)
        hg₁.integrableOn (hg₂.const_mul (1 - R)).integrableOn,
      integral_const_mul, integral_const_mul]
  rw [hcongr, hsplit, hint_g₁, hint_g₂, hint_g₃]
  ring

/-- Closed-form bivariate normal evaluation of `reflectedLognormalExpectation` on
`putBarrierPayoff` from equation `(3.12)` of `arXiv:2203.05719v1`. -/
theorem reflectedLognormalExpectation_putBarrierPayoff {B L x E R τ₁ τ₂ : ℝ}
    (hB : 0 < B) (hBL : B < L) (hx : 0 < x) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) :
    reflectedLognormalExpectation (putBarrierPayoff B L E R τ₂) B x τ₁ =
      (E - R) * (stdNormCDF (normDist (x / B) τ₁) - stdNormCDF (normDist (x / L) τ₁) -
        (x / B) * (stdNormCDF (normDist (B / x) τ₁) -
          stdNormCDF (normDist (B ^ 2 / (L * x)) τ₁))) -
      (1 - R) * (bivariateNormCDF (normDist (x / B) (τ₁ + τ₂)) (normDist (x / B) τ₁)
          (√(τ₁ / (τ₁ + τ₂))) -
        bivariateNormCDF (normDist (x / B) (τ₁ + τ₂)) (normDist (x / L) τ₁)
          (√(τ₁ / (τ₁ + τ₂))) -
        (x / B) * (bivariateNormCDF (normDist (B / x) (τ₁ + τ₂)) (normDist (B / x) τ₁)
            (√(τ₁ / (τ₁ + τ₂))) -
          bivariateNormCDF (normDist (B / x) (τ₁ + τ₂)) (normDist (B ^ 2 / (L * x)) τ₁)
            (√(τ₁ / (τ₁ + τ₂)))) +
        bivariateNormCDF (normDist (x / B) (τ₁ + τ₂)) (-normDist (x / B) τ₁)
          (-√(τ₁ / (τ₁ + τ₂))) -
        bivariateNormCDF (normDist (x / B) (τ₁ + τ₂)) (-normDist (L * x / B ^ 2) τ₁)
          (-√(τ₁ / (τ₁ + τ₂))) -
        (x / B) * (bivariateNormCDF (normDist (B / x) (τ₁ + τ₂)) (-normDist (B / x) τ₁)
            (-√(τ₁ / (τ₁ + τ₂))) -
          bivariateNormCDF (normDist (B / x) (τ₁ + τ₂)) (-normDist (L / x) τ₁)
            (-√(τ₁ / (τ₁ + τ₂))))) := by
  have hL : 0 < L := hB.trans hBL
  rw [reflectedLognormalExpectation_def,
    gaussianReal_put_spot hx hB hBL hτ₁ hτ₂,
    gaussianReal_put_spot (div_pos (sq_pos_of_pos hB) hx) hB hBL hτ₁ hτ₂]
  have hd1 : B ^ 2 / x / B = B / x := by field_simp [hB.ne', hx.ne']
  have hd2 : B ^ 2 / x / L = B ^ 2 / (L * x) := by field_simp [hL.ne', hx.ne']
  have hd3 : B / (B ^ 2 / x) = x / B := by field_simp [hB.ne', hx.ne']
  have hd4 : L / (B ^ 2 / x) = L * x / B ^ 2 := by field_simp [hB.ne', hx.ne']
  rw [hd1, hd2, hd3, hd4]
  field_simp [hB.ne', hx.ne']
  ring

private theorem gaussianReal_call_spot {y B L E R τ₁ τ₂ : ℝ}
    (hy : 0 < y) (hB : 0 < B) (hL : 0 < L) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) :
    (∫ z : ℝ, callBarrierPayoff L B E R τ₂ (lognormalSpot y τ₁ z) ∂gaussianReal 0 1) =
      (R - E) * stdNormCDF (normDist (y / L) τ₁) +
        (1 - R) * bivariateNormCDF (normDist (y / B) (τ₁ + τ₂)) (normDist (y / L) τ₁)
          (√(τ₁ / (τ₁ + τ₂))) -
        (1 - R) * (y / B) *
          bivariateNormCDF (normDist (B / y) (τ₁ + τ₂)) (-normDist (L / y) τ₁)
            (-√(τ₁ / (τ₁ + τ₂))) := by
  let α : ℝ := -normDist (y / L) τ₁
  have hpre : (fun z : ℝ ↦ lognormalSpot y τ₁ z) ⁻¹' Ioi L = Ioi α := by
    ext z
    simp only [mem_preimage, mem_Ioi, α]
    exact lt_lognormalSpot_iff hy hL hτ₁ z
  let g₁ : ℝ → ℝ := fun z ↦ gaussianPDFReal 0 1 z * (R - E)
  let g₂ : ℝ → ℝ := fun z ↦
    gaussianPDFReal 0 1 z * stdNormCDF (normDist (lognormalSpot y τ₁ z / B) τ₂)
  let g₃ : ℝ → ℝ := fun z ↦
    gaussianPDFReal 0 1 z * (lognormalSpot y τ₁ z / B) *
      stdNormCDF (normDist (B / lognormalSpot y τ₁ z) τ₂)
  have hg₁ : Integrable g₁ volume := (integrable_gaussianPDFReal 0 1).mul_const (R - E)
  have hg₂ : Integrable g₂ volume := integrable_gaussianPDFReal_mul_stdNormCDF _ (by
    simp only [normDist_def, lognormalSpot_def]; fun_prop)
  have hg₃ : Integrable g₃ volume :=
    integrable_gaussianPDFReal_mul_spot_mul_stdNormCDF hy hB hτ₁ _ (by
      simp only [normDist_def, lognormalSpot_def]; fun_prop)
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hcongr : (∫ z : ℝ, gaussianPDFReal 0 1 z •
      callBarrierPayoff L B E R τ₂ (lognormalSpot y τ₁ z)) =
      ∫ z in Ioi α, (g₁ z + (1 - R) * g₂ z - (1 - R) * g₃ z) := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    by_cases hz : lognormalSpot y τ₁ z ∈ Ioi L
    · have hz' : z ∈ Ioi α := by rwa [← hpre]
      simp only [callBarrierPayoff_def, indicator_of_mem hz, indicator_of_mem hz',
        smul_eq_mul, g₁, g₂, g₃]
      ring
    · have hz' : z ∉ Ioi α := by rwa [← hpre]
      simp [callBarrierPayoff_def, indicator_of_notMem hz, indicator_of_notMem hz']
  have hint_g₁ : (∫ z in Ioi α, g₁ z) = (R - E) * stdNormCDF (normDist (y / L) τ₁) := by
    dsimp [g₁]
    rw [integral_mul_const, setIntegral_congr_set Ioi_ae_eq_Ici,
      ← integral_indicator measurableSet_Ici,
      ← integral_neg_eq_self (fun z ↦ (Ici α).indicator (gaussianPDFReal 0 1) z)]
    have hneg_ind : (∫ z : ℝ, (Ici α).indicator (gaussianPDFReal 0 1) (-z)) =
        ∫ u in Iic (-α), gaussianPDFReal 0 1 u := by
      rw [← integral_indicator measurableSet_Iic]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      by_cases hu : u ≤ -α
      · have hu1 : -u ∈ Ici α := by simp [mem_Ici]; linarith
        have hu2 : u ∈ Iic (-α) := hu
        simp [hu1, hu2, gaussianPDFReal_zero_one]
      · have hu1 : -u ∉ Ici α := by simp [mem_Ici]; linarith
        have hu2 : u ∉ Iic (-α) := hu
        simp [hu1, hu2]
    rw [hneg_ind, integral_Iic_gaussianPDFReal 0 one_ne_zero (-α),
      ← cdf_gaussianReal_eq 0 one_ne_zero (-α), ← stdNormCDF_def]
    dsimp [α]
    rw [neg_neg, mul_comm]
  have hint_g₂ : (∫ z in Ioi α, g₂ z) =
      bivariateNormCDF (normDist (y / B) (τ₁ + τ₂)) (normDist (y / L) τ₁)
        (√(τ₁ / (τ₁ + τ₂))) := by
    dsimp [g₂]
    rw [integral_Ioi_gaussianReal_mul_stdNormCDF_normDist hy hB hτ₁ hτ₂ α]
    dsimp [α]
    rw [neg_neg, bivariateNormCDF_symm]
  have hint_g₃ : (∫ z in Ioi α, g₃ z) =
      (y / B) * bivariateNormCDF (normDist (B / y) (τ₁ + τ₂)) (-normDist (L / y) τ₁)
        (-√(τ₁ / (τ₁ + τ₂))) := by
    dsimp [g₃]
    rw [integral_Ioi_gaussianReal_mul_spot_mul_stdNormCDF_normDist hy hB hτ₁ hτ₂ α]
    have hs : -(α - √τ₁) = -normDist (L / y) τ₁ := by
      dsimp [α]
      have hinv := normDist_inv_shift (u := y / L) hτ₁
      rw [inv_div] at hinv
      linarith
    rw [hs, bivariateNormCDF_symm]
  have hsplit : (∫ z in Ioi α, (g₁ z + (1 - R) * g₂ z - (1 - R) * g₃ z)) =
      (∫ z in Ioi α, g₁ z) + (1 - R) * (∫ z in Ioi α, g₂ z) -
        (1 - R) * (∫ z in Ioi α, g₃ z) := by
    rw [integral_sub (f := fun z ↦ g₁ z + (1 - R) * g₂ z) (g := fun z ↦ (1 - R) * g₃ z)
        (hg₁.add (hg₂.const_mul (1 - R))).integrableOn (hg₃.const_mul (1 - R)).integrableOn,
      integral_add (f := g₁) (g := fun z ↦ (1 - R) * g₂ z)
        hg₁.integrableOn (hg₂.const_mul (1 - R)).integrableOn,
      integral_const_mul, integral_const_mul]
  rw [hcongr, hsplit, hint_g₁, hint_g₂, hint_g₃]
  ring

/-- Closed-form bivariate normal evaluation of `reflectedLognormalExpectation` on
`callBarrierPayoff` from equation `(3.15)` of `arXiv:2203.05719v1`. -/
theorem reflectedLognormalExpectation_callBarrierPayoff {B L x E R τ₁ τ₂ : ℝ}
    (hB : 0 < B) (hL : 0 < L) (hx : 0 < x) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) :
    reflectedLognormalExpectation (callBarrierPayoff L B E R τ₂) B x τ₁ =
      (R - E) * (stdNormCDF (normDist (x / L) τ₁) -
        (x / B) * stdNormCDF (normDist (B ^ 2 / (L * x)) τ₁)) +
      (1 - R) * (bivariateNormCDF (normDist (x / B) (τ₁ + τ₂)) (normDist (x / L) τ₁)
          (√(τ₁ / (τ₁ + τ₂))) -
        (x / B) * bivariateNormCDF (normDist (B / x) (τ₁ + τ₂)) (normDist (B ^ 2 / (L * x)) τ₁)
          (√(τ₁ / (τ₁ + τ₂))) +
        bivariateNormCDF (normDist (x / B) (τ₁ + τ₂)) (-normDist (L * x / B ^ 2) τ₁)
          (-√(τ₁ / (τ₁ + τ₂))) -
        (x / B) * bivariateNormCDF (normDist (B / x) (τ₁ + τ₂)) (-normDist (L / x) τ₁)
          (-√(τ₁ / (τ₁ + τ₂)))) := by
  rw [reflectedLognormalExpectation_def,
    gaussianReal_call_spot hx hB hL hτ₁ hτ₂,
    gaussianReal_call_spot (div_pos (sq_pos_of_pos hB) hx) hB hL hτ₁ hτ₂]
  have hd1 : B ^ 2 / x / B = B / x := by field_simp [hB.ne', hx.ne']
  have hd2 : B ^ 2 / x / L = B ^ 2 / (L * x) := by field_simp [hL.ne', hx.ne']
  have hd3 : B / (B ^ 2 / x) = x / B := by field_simp [hB.ne', hx.ne']
  have hd4 : L / (B ^ 2 / x) = L * x / B ^ 2 := by field_simp [hB.ne', hx.ne']
  rw [hd1, hd2, hd3, hd4]
  field_simp [hB.ne', hx.ne']
  ring

end Papers.arxiv_2203_05719

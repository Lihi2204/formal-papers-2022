module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naresh Garg, Neeraj Misra, "A unified study
   for estimation of order restricted location/scale parameters under the generalized Pitman
   nearness criterion", arXiv:2209.10803, https://arxiv.org/abs/2209.10803. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_10803.ScaleTheorems
public import Mathlib.Probability.Distributions.Beta

import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.Beta.Quantile
import TauCeti.Probability.Quantile.Map

/-!
# Power Distribution Scale Models: Examples 4.1.2 and 4.2.2

Formalization of Examples 4.1.2 and 4.2.2 in Garg and Misra (`arXiv:2209.10803`): independent
power-law (`Beta(αᵢ, 1)`) scale observations `(X₁, X₂)` with positive shape parameters `α₁, α₂`
and `0 < θ₁ ≤ θ₂` under generalized Pitman nearness (`GPN`).

## Main declarations

* `bivariatePowerZeroPDF`, `isBivariatePosDensity_bivariatePowerZeroPDF`,
  `bivariateScaleMeasure_bivariatePowerZeroPDF_eq_map`, `quantile_betaMeasure_one_right_half`,
  `scaleDiffPDF_bivariatePowerZeroPDF_eq`, `scaleCondMeasure1_bivariatePowerZeroPDF_eq`,
  `scaleCondMeasure2_bivariatePowerZeroPDF_eq`, `scaleCondMedian1_bivariatePowerZeroPDF_eq`,
  `scaleCondMedian2_bivariatePowerZeroPDF_eq`, `bivariateScale_bivariatePowerZeroPDF_ratio_Ioo_pos`.
* Example 4.1.2 (`θ₁`): `powerEst1PNSEE`, `powerEst1PNSEEStar`,
  `powerEst1PNSEEStar_eq_piecewise`, `powerEst1PNSEE_isGenPitmanNearest`,
  `powerEst1PNSEEStar_nearer_pnsee`, `powerEst1_intermediate_nearer_pnsee`.
* Example 4.2.2 (`θ₂`): `powerEst2PNSEE`, `powerEst2PNSEEStar`,
  `powerEst2PNSEEStar_eq_max_mul`, `powerEst2PNSEE_isGenPitmanNearest`,
  `powerEst2PNSEEStar_nearer_pnsee`, `powerEst2_intermediate_nearer_pnsee`.

## Source correspondence & errata

* `Paper4.tex` (`arXiv:2209.10803`): Example 4.1.2 (L861–888)
  and Example 4.2.2 (L1008–1030).
* Examples 4.1.2 `(ii)` and 4.2.2 `(ii)` incorporate the repaired strict boundary cutoff `<` vs
  `≥` noted in `README.md#formalization-notes` (and `ContinuousAt W 1` from Lemma 4.1).
-/

public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2209_10803

section PowerDensityAndQuantiles

private lemma beta_one_right {α : ℝ} (hα : 0 < α) : beta α 1 = 1 / α := by
  rw [beta, Real.Gamma_one, mul_one, Real.Gamma_add_one hα.ne', mul_comm α, ← div_div,
    div_self (Real.Gamma_pos_of_pos hα).ne']
private lemma betaPDFReal_one_right {α : ℝ} (hα : 0 < α) (x : ℝ) :
    betaPDFReal α 1 x = if 0 < x ∧ x < 1 then α * x ^ (α - 1) else 0 := by
  rw [betaPDFReal, beta_one_right hα]
  simp only [one_div_one_div, sub_self, Real.rpow_zero, mul_one]
private lemma integral_betaPDFReal_one_right_eq_one {α : ℝ} (hα : 0 < α) :
    ∫ x : ℝ, betaPDFReal α 1 x = 1 := by
  have _ := isProbabilityMeasureBeta hα zero_lt_one
  simpa using (TauCeti.Probability.integral_betaMeasure_eq hα zero_lt_one (fun _ ↦ (1 : ℝ))).symm
private lemma integral_scaled_betaPDFReal_one_right {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    ∫ y in Ioi (0 : ℝ), c⁻¹ * betaPDFReal α 1 (y / c) = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy ↦ by
      simp [betaPDFReal_one_right hα,
        not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hy) hc.le)]),
    integral_const_mul, Measure.integral_comp_div (fun u ↦ betaPDFReal α 1 u) c, smul_eq_mul,
    abs_of_pos hc, integral_betaPDFReal_one_right_eq_one hα, mul_one, inv_mul_cancel₀ hc.ne']
private lemma scaled_betaPDFReal_eq_ite {α c : ℝ} (hα : 0 < α) (hc : 0 < c) (s : ℝ) :
    c⁻¹ * betaPDFReal α 1 (s / c) = if 0 < s ∧ s < c then α * s ^ (α - 1) / c ^ α else 0 := by
  rw [betaPDFReal_one_right hα]; by_cases hs : 0 < s ∧ s < c
  · have hsc : 0 < s / c ∧ s / c < 1 := ⟨div_pos hs.1 hc, (div_lt_one hc).2 hs.2⟩
    have hpow : c * c ^ (α - 1) = c ^ α := by
      rw [← Real.rpow_one_add' hc.le (by linarith : 1 + (α - 1) ≠ 0)]; congr 1; ring
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hsc h, ite_eq_left_iff.mpr fun h ↦ absurd hs h,
      Real.div_rpow hs.1.le hc.le, ← hpow]; field_simp [hc.ne', (Real.rpow_pos_of_pos hc _).ne']
  · have hsc : ¬(0 < s / c ∧ s / c < 1) := fun h ↦ hs
      ⟨(div_pos_iff_of_pos_right hc).1 h.1, (div_lt_one hc).1 h.2⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsc, ite_eq_right_iff.mpr fun h ↦ absurd h hs,
      mul_zero]

/-- Baseline bivariate density of independent `Beta(α₁, 1)` and `Beta(α₂, 1)` power laws on
`(0, 1)²`. -/
def bivariatePowerZeroPDF (α₁ α₂ : ℝ) (p : ℝ × ℝ) : ℝ :=
  betaPDFReal α₁ 1 p.1 * betaPDFReal α₂ 1 p.2
/-- Function-level unfolding lemma for `bivariatePowerZeroPDF`. -/
theorem bivariatePowerZeroPDF_def (α₁ α₂ : ℝ) :
    bivariatePowerZeroPDF α₁ α₂ = fun p ↦ betaPDFReal α₁ 1 p.1 * betaPDFReal α₂ 1 p.2 := by rfl
/-- Pointwise unfolding lemma for `bivariatePowerZeroPDF`. -/
@[simp] theorem bivariatePowerZeroPDF_apply (α₁ α₂ : ℝ) (p : ℝ × ℝ) :
    bivariatePowerZeroPDF α₁ α₂ p = betaPDFReal α₁ 1 p.1 * betaPDFReal α₂ 1 p.2 := by rfl
/-- Explicit power-law formula for `bivariatePowerZeroPDF` on `(0, 1) × (0, 1)`. -/
theorem bivariatePowerZeroPDF_eq_on_Ioo {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) {p : ℝ × ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    bivariatePowerZeroPDF α₁ α₂ p = α₁ * α₂ * p.1 ^ (α₁ - 1) * p.2 ^ (α₂ - 1) := by
  rw [bivariatePowerZeroPDF_apply, betaPDFReal_one_right hα₁, betaPDFReal_one_right hα₂]
  simp only [hp.1.1, hp.1.2, hp.2.1, hp.2.2, and_self, ↓reduceIte]; ring
/-- `bivariatePowerZeroPDF` vanishes outside `(0, 1) × (0, 1)`. -/
theorem bivariatePowerZeroPDF_eq_zero_of_notMem {α₁ α₂ : ℝ} {p : ℝ × ℝ}
    (hp : p ∉ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) : bivariatePowerZeroPDF α₁ α₂ p = 0 := by
  rw [bivariatePowerZeroPDF_apply, betaPDFReal, betaPDFReal]
  rcases not_and_or.1 (fun h : (0 < p.1 ∧ p.1 < 1) ∧ (0 < p.2 ∧ p.2 < 1) ↦ hp ⟨h.1, h.2⟩) with
    h | h <;> simp [h]
/-- `bivariatePowerZeroPDF α₁ α₂` is a bivariate positive probability density for `0 < α₁, α₂`. -/
theorem isBivariatePosDensity_bivariatePowerZeroPDF {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    IsBivariatePosDensity (bivariatePowerZeroPDF α₁ α₂) := by
  rw [isBivariatePosDensity_iff]
  refine ⟨fun p ↦ mul_nonneg (TauCeti.Probability.betaPDFReal_nonneg hα₁ zero_lt_one p.1)
      (TauCeti.Probability.betaPDFReal_nonneg hα₂ zero_lt_one p.2),
    fun p hp ↦ bivariatePowerZeroPDF_eq_zero_of_notMem fun hmem ↦ hp ⟨hmem.1.1, hmem.2.1⟩,
    ((measurable_betaPDFReal α₁ 1).comp measurable_fst).mul
      ((measurable_betaPDFReal α₂ 1).comp measurable_snd), ?_⟩
  simp_rw [bivariatePowerZeroPDF_apply]
  rw [Measure.volume_eq_prod, integral_prod_mul, integral_betaPDFReal_one_right_eq_one hα₁,
    integral_betaPDFReal_one_right_eq_one hα₂, mul_one]
/-- `bivariateScaleMeasure (bivariatePowerZeroPDF α₁ α₂) θ` is the scaled product of independent
`Beta(α₁, 1)` and `Beta(α₂, 1)` laws. -/
theorem bivariateScaleMeasure_bivariatePowerZeroPDF_eq_map {α₁ α₂ : ℝ} (hα₁ : 0 < α₁)
    {θ : ℝ × ℝ} (hθ : 0 < θ.1 ∧ 0 < θ.2) :
    bivariateScaleMeasure (bivariatePowerZeroPDF α₁ α₂) θ =
      ((betaMeasure α₁ 1).prod (betaMeasure α₂ 1)).map (fun z ↦ (θ.1 * z.1, θ.2 * z.2)) := by
  have hprod : (betaMeasure α₁ 1).prod (betaMeasure α₂ 1) = (volume : Measure (ℝ × ℝ)).withDensity
      (fun z ↦ ENNReal.ofReal (bivariatePowerZeroPDF α₁ α₂ z)) := by
    rw [TauCeti.Probability.betaMeasure_eq_withDensity_ofReal,
      TauCeti.Probability.betaMeasure_eq_withDensity_ofReal, Measure.volume_eq_prod,
      prod_withDensity (measurable_betaPDFReal α₁ 1).ennreal_ofReal
        (measurable_betaPDFReal α₂ 1).ennreal_ofReal]
    exact congrArg volume.withDensity (funext fun z ↦ by
      rw [bivariatePowerZeroPDF_apply,
        ← ENNReal.ofReal_mul (TauCeti.Probability.betaPDFReal_nonneg hα₁ zero_lt_one z.1)])
  rw [hprod, bivariateScaleMeasure_eq_map hθ]
/-- Median of `Beta(α, 1)` is `2 ^ (-α⁻¹)`. -/
theorem quantile_betaMeasure_one_right_half {α : ℝ} (hα : 0 < α) :
    (betaMeasure α 1).quantile (1 / 2) = (2 : ℝ) ^ (-α⁻¹) := by
  rw [TauCeti.Probability.quantile_betaMeasure_one_right hα (by norm_num), one_div,
    Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]

private lemma map_mul_betaMeasure_one_right_eq_withDensity {α c : ℝ} (hc : 0 < c) :
    (betaMeasure α 1).map (c * ·) =
      volume.withDensity fun s ↦ ENNReal.ofReal (c⁻¹ * betaPDFReal α 1 (s / c)) := by
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ c hc.ne').toMeasurableEquiv
  have hmap : (volume : Measure ℝ).map e = ENNReal.ofReal c⁻¹ • volume := by
    simpa [e, abs_of_pos (inv_pos.2 hc)] using Real.map_volume_mul_left hc.ne'
  rw [TauCeti.Probability.betaMeasure_eq_withDensity_ofReal, show (c * ·) = e from rfl,
    e.map_withDensity, hmap, withDensity_smul_measure,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine congrArg volume.withDensity (funext fun s ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.2 hc.le)]
  change ENNReal.ofReal (c⁻¹ * betaPDFReal α 1 (c⁻¹ * s)) = _; rw [div_eq_inv_mul]
private lemma hasStrictMedianNeighborhood_scaled_beta {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    HasStrictMedianNeighborhood
      (volume.withDensity fun s ↦ ENNReal.ofReal (c⁻¹ * betaPDFReal α 1 (s / c)))
      ((2 : ℝ) ^ (-α⁻¹) * c) := by
  have hrpow_pos : 0 < (2 : ℝ) ^ (-α⁻¹) := Real.rpow_pos_of_pos (by norm_num) _
  have hrpow_lt : (2 : ℝ) ^ (-α⁻¹) < 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (neg_lt_zero.2 (inv_pos.2 hα))
  exact hasStrictMedianNeighborhood_withDensity_of_pos_Ioo (a := 0) (b := c)
    (measurable_const.mul ((measurable_betaPDFReal α 1).comp (measurable_id.div_const c)))
    ⟨mul_pos hrpow_pos hc, (mul_lt_iff_lt_one_left hc).2 hrpow_lt⟩ fun s hs ↦
      mul_pos (inv_pos.2 hc)
        (betaPDFReal_pos (div_pos hs.1 hc) ((div_lt_one hc).2 hs.2) hα zero_lt_one)

/-- `Beta(α, 1)` satisfies `HasStrictMedianNeighborhood` at its median `2 ^ (-α⁻¹)`. -/
theorem hasStrictMedianNeighborhood_betaMeasure_one_right_half {α : ℝ} (hα : 0 < α) :
    HasStrictMedianNeighborhood (betaMeasure α 1) ((2 : ℝ) ^ (-α⁻¹)) := by
  have heq : betaMeasure α 1 =
      volume.withDensity fun s ↦ ENNReal.ofReal ((1 : ℝ)⁻¹ * betaPDFReal α 1 (s / 1)) := by
    rw [TauCeti.Probability.betaMeasure_eq_withDensity_ofReal]
    exact congrArg volume.withDensity (funext fun s ↦ by simp)
  rw [heq, ← mul_one ((2 : ℝ) ^ (-α⁻¹))]
  exact hasStrictMedianNeighborhood_scaled_beta hα zero_lt_one
/-- Unrestricted 1D `PNSEE` optimality for `Beta(α, 1)`: `y ↦ 2 ^ α⁻¹ * y` is `IsGenPitmanNearest`
among `{c * · | c > 0}` on `(0, ∞)`. -/
theorem powerPNSEE_isGenPitmanNearest_const {α : ℝ} (hα : 0 < α) {W : ℝ → ℝ}
    (hW : IsGeneralScaleLoss W) (hWc : ContinuousAt W 1) :
    IsGenPitmanNearest (fun θ : ℝ ↦ (betaMeasure α 1).map (fun z ↦ θ * z))
      (fun θ a ↦ W (a / θ)) (Ioi (0 : ℝ)) {fun y : ℝ ↦ c * y | c > 0}
      (fun y ↦ (2 : ℝ) ^ α⁻¹ * y) := by
  have _ := isProbabilityMeasureBeta hα zero_lt_one
  have _ : NullSingletonClass (betaMeasure α 1) :=
    ⟨fun x ↦ withDensity_absolutelyContinuous _ _ (measure_singleton x)⟩
  have hIic : (betaMeasure α 1) (Iic 0) = 0 := by
    rw [betaMeasure, withDensity_apply _ measurableSet_Iic,
      setLIntegral_eq_zero measurableSet_Iic fun x hx ↦ betaPDF_eq_zero_of_nonpos hx]
  have hinv : ((betaMeasure α 1).quantile (1 / 2))⁻¹ = (2 : ℝ) ^ α⁻¹ := by
    rw [quantile_betaMeasure_one_right_half hα, Real.rpow_neg (by norm_num), inv_inv]
  simpa only [hinv] using pnsee_isGenPitmanNearest_const hIic
    (by rw [quantile_betaMeasure_one_right_half hα]
        exact hasStrictMedianNeighborhood_betaMeasure_one_right_half hα) hW hWc

private def powerDiffNorm (α₁ α₂ lam t : ℝ) : ℝ :=
  (α₁ * α₂ / (α₁ + α₂)) * (t ^ (α₂ - 1) / lam ^ α₂) * (min 1 (lam / t)) ^ (α₁ + α₂)
private lemma powerDiffNorm_pos {α₁ α₂ lam t : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hlam : 0 < lam) (ht : 0 < t) : 0 < powerDiffNorm α₁ α₂ lam t := by
  unfold powerDiffNorm
  set c := min 1 (lam / t); have hc : 0 < c := lt_min zero_lt_one (div_pos hlam ht); positivity
private lemma power_slice1_eq {α₁ α₂ lam t : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hlam : 0 < lam) (ht : 0 < t) (s : ℝ) :
    (s / lam) * bivariatePowerZeroPDF α₁ α₂ (s, s * t / lam) =
      powerDiffNorm α₁ α₂ lam t *
        ((min 1 (lam / t))⁻¹ * betaPDFReal (α₁ + α₂) 1 (s / min 1 (lam / t))) := by
  set c₁ := min 1 (lam / t); have hc₁ : 0 < c₁ := lt_min zero_lt_one (div_pos hlam ht)
  have hα : 0 < α₁ + α₂ := add_pos hα₁ hα₂; by_cases hs : 0 < s ∧ s < c₁
  · have hs1 : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
    have hs2 : s * t / lam ∈ Ioo (0 : ℝ) 1 := ⟨div_pos (mul_pos hs.1 ht) hlam,
      (div_lt_one hlam).2 ((lt_div_iff₀ ht).1 (hs.2.trans_le (min_le_right _ _)))⟩
    rw [bivariatePowerZeroPDF_eq_on_Ioo hα₁ hα₂ (mem_prod.2 ⟨hs1, hs2⟩),
      scaled_betaPDFReal_eq_ite hα hc₁, ite_eq_left_iff.mpr fun h ↦ absurd hs h, powerDiffNorm,
      Real.div_rpow (mul_pos hs.1 ht).le hlam.le, Real.mul_rpow hs.1.le ht.le]
    have hpow_s : s * s ^ (α₁ - 1) * s ^ (α₂ - 1) = s ^ (α₁ + α₂ - 1) := by
      rw [← Real.rpow_one_add' hs.1.le (by linarith), ← Real.rpow_add hs.1]; congr 1; ring
    have hpow_lam : lam * lam ^ (α₂ - 1) = lam ^ α₂ := by
      rw [← Real.rpow_one_add' hlam.le (by linarith)]; congr 1; ring
    calc (s / lam) * (α₁ * α₂ * s ^ (α₁ - 1) * (s ^ (α₂ - 1) * t ^ (α₂ - 1) / lam ^ (α₂ - 1)))
        = α₁ * α₂ * (s * s ^ (α₁ - 1) * s ^ (α₂ - 1)) * t ^ (α₂ - 1) /
            (lam * lam ^ (α₂ - 1)) := by ring
      _ = α₁ * α₂ * s ^ (α₁ + α₂ - 1) * t ^ (α₂ - 1) / lam ^ α₂ := by rw [hpow_s, hpow_lam]
      _ = _ := by
          field_simp [hα.ne', (Real.rpow_pos_of_pos hc₁ _).ne', (Real.rpow_pos_of_pos hlam _).ne']
          rfl
  · have hnot1 : (s, s * t / lam) ∉ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := fun hmem ↦ hs
      ⟨hmem.1.1, lt_min hmem.1.2 ((lt_div_iff₀ ht).2 ((div_lt_one hlam).1 hmem.2.2))⟩
    rw [bivariatePowerZeroPDF_eq_zero_of_notMem hnot1, scaled_betaPDFReal_eq_ite hα hc₁,
      ite_eq_right_iff.mpr fun h ↦ absurd h hs]; ring
private lemma power_slice2_eq {α₁ α₂ lam t : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hlam : 0 < lam) (ht : 0 < t) (s : ℝ) :
    (lam * s / t ^ 2) * bivariatePowerZeroPDF α₁ α₂ (lam * s / t, s) =
      powerDiffNorm α₁ α₂ lam t *
        ((min 1 (t / lam))⁻¹ * betaPDFReal (α₁ + α₂) 1 (s / min 1 (t / lam))) := by
  have h1 := power_slice1_eq hα₂ hα₁ ht hlam s
  have hpdf : bivariatePowerZeroPDF α₂ α₁ (s, s * lam / t) =
      bivariatePowerZeroPDF α₁ α₂ (lam * s / t, s) := by
    rw [bivariatePowerZeroPDF_apply, bivariatePowerZeroPDF_apply, mul_comm, mul_comm s lam]
  have hnorm : (lam / t) * powerDiffNorm α₂ α₁ t lam = powerDiffNorm α₁ α₂ lam t := by
    unfold powerDiffNorm
    have hmin : min 1 (t / lam) = (t / lam) * min 1 (lam / t) := by
      rw [mul_min_of_nonneg _ _ (div_nonneg ht.le hlam.le), mul_one,
        div_mul_div_cancel₀ hlam.ne', div_self ht.ne', min_comm]
    rw [hmin, add_comm α₂ α₁, Real.mul_rpow (div_nonneg ht.le hlam.le)
        (le_min zero_le_one (div_nonneg hlam.le ht.le)), Real.div_rpow ht.le hlam.le]
    have hlam_pow : lam * lam ^ (α₁ - 1) * lam ^ α₂ = lam ^ (α₁ + α₂) := by
      rw [← Real.rpow_one_add' hlam.le (by linarith), show 1 + (α₁ - 1) = α₁ by ring,
        ← Real.rpow_add hlam]
    have ht_pow : t * t ^ α₁ * t ^ (α₂ - 1) = t ^ (α₁ + α₂) := by
      rw [← Real.rpow_one_add' ht.le (by linarith), ← Real.rpow_add ht]; congr 1; ring
    have hfrac : (lam / t) * (lam ^ (α₁ - 1) / t ^ α₁) * (t ^ (α₁ + α₂) / lam ^ (α₁ + α₂)) =
        t ^ (α₂ - 1) / lam ^ α₂ := by
      rw [← hlam_pow, ← ht_pow]
      field_simp [hlam.ne', ht.ne', (Real.rpow_pos_of_pos hlam _).ne',
        (Real.rpow_pos_of_pos ht _).ne']
    calc (lam / t) * ((α₂ * α₁ / (α₁ + α₂)) * (lam ^ (α₁ - 1) / t ^ α₁) *
            (t ^ (α₁ + α₂) / lam ^ (α₁ + α₂) * min 1 (lam / t) ^ (α₁ + α₂)))
        = (α₁ * α₂ / (α₁ + α₂)) *
            ((lam / t) * (lam ^ (α₁ - 1) / t ^ α₁) * (t ^ (α₁ + α₂) / lam ^ (α₁ + α₂))) *
            min 1 (lam / t) ^ (α₁ + α₂) := by ring
      _ = _ := by rw [hfrac]
  have hscale := congrArg ((lam / t) * ·) h1
  rwa [hpdf, ← mul_assoc, show (lam / t) * (s / t) = lam * s / t ^ 2 by ring,
    ← mul_assoc, hnorm, add_comm α₂ α₁] at hscale

/-- Explicit marginal p.d.f. of `D = X₂ / X₁` for independent `Beta(α₁, 1)` and `Beta(α₂, 1)`
power scale observations. -/
theorem scaleDiffPDF_bivariatePowerZeroPDF_eq {α₁ α₂ lam t : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hlam : 0 < lam) (ht : 0 < t) :
    scaleDiffPDF (bivariatePowerZeroPDF α₁ α₂) lam t =
      (α₁ * α₂ / (α₁ + α₂)) * (t ^ (α₂ - 1) / lam ^ α₂) * (min 1 (lam / t)) ^ (α₁ + α₂) := by
  rw [scaleDiffPDF_of_pos ht hlam]; simp_rw [power_slice1_eq hα₁ hα₂ hlam ht]
  rw [integral_const_mul,
    integral_scaled_betaPDFReal_one_right (add_pos hα₁ hα₂) (lt_min zero_lt_one (div_pos hlam ht)),
    mul_one]; rfl
/-- `scaleDiffPDF` of `bivariatePowerZeroPDF` is strictly positive for all `0 < lam, 0 < t`. -/
theorem scaleDiffPDF_bivariatePowerZeroPDF_pos {α₁ α₂ lam t : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hlam : 0 < lam) (ht : 0 < t) :
    0 < scaleDiffPDF (bivariatePowerZeroPDF α₁ α₂) lam t := by
  rw [scaleDiffPDF_bivariatePowerZeroPDF_eq hα₁ hα₂ hlam ht]
  exact powerDiffNorm_pos hα₁ hα₂ hlam ht
/-- Conditional p.d.f. of `Z₁` given `D = t` as a rescaled `Beta(α₁ + α₂, 1)` density. -/
theorem scaleCondPDF1_bivariatePowerZeroPDF_eq {α₁ α₂ lam t : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hlam : 0 < lam) (ht : 0 < t) (s : ℝ) :
    scaleCondPDF1 (bivariatePowerZeroPDF α₁ α₂) lam t s =
      (min 1 (lam / t))⁻¹ * betaPDFReal (α₁ + α₂) 1 (s / min 1 (lam / t)) := by
  by_cases hs : 0 < s
  · rw [scaleCondPDF1_of_pos hs ht hlam, power_slice1_eq hα₁ hα₂ hlam ht,
      scaleDiffPDF_bivariatePowerZeroPDF_eq hα₁ hα₂ hlam ht]
    exact mul_div_cancel_left₀ _ (powerDiffNorm_pos hα₁ hα₂ hlam ht).ne'
  · rw [scaleCondPDF1_def, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hs,
      scaled_betaPDFReal_eq_ite (add_pos hα₁ hα₂) (lt_min zero_lt_one (div_pos hlam ht)),
      ite_eq_right_iff.mpr fun h ↦ absurd h.1 hs]
/-- Explicit piecewise formula for the conditional p.d.f. of `Z₁` given `D = t`. -/
theorem scaleCondPDF1_bivariatePowerZeroPDF_eq_ite {α₁ α₂ lam t : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hlam : 0 < lam) (ht : 0 < t) (s : ℝ) :
    scaleCondPDF1 (bivariatePowerZeroPDF α₁ α₂) lam t s =
      if 0 < s ∧ s < min 1 (lam / t) then
        (α₁ + α₂) * s ^ (α₁ + α₂ - 1) / (min 1 (lam / t)) ^ (α₁ + α₂) else 0 := by
  rw [scaleCondPDF1_bivariatePowerZeroPDF_eq hα₁ hα₂ hlam ht,
    scaled_betaPDFReal_eq_ite (add_pos hα₁ hα₂) (lt_min zero_lt_one (div_pos hlam ht))]
/-- Conditional p.d.f. of `Z₂` given `D = t` as a rescaled `Beta(α₁ + α₂, 1)` density. -/
theorem scaleCondPDF2_bivariatePowerZeroPDF_eq {α₁ α₂ lam t : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hlam : 0 < lam) (ht : 0 < t) (s : ℝ) :
    scaleCondPDF2 (bivariatePowerZeroPDF α₁ α₂) lam t s =
      (min 1 (t / lam))⁻¹ * betaPDFReal (α₁ + α₂) 1 (s / min 1 (t / lam)) := by
  by_cases hs : 0 < s
  · rw [scaleCondPDF2_of_pos hs ht hlam, power_slice2_eq hα₁ hα₂ hlam ht,
      scaleDiffPDF_bivariatePowerZeroPDF_eq hα₁ hα₂ hlam ht]
    exact mul_div_cancel_left₀ _ (powerDiffNorm_pos hα₁ hα₂ hlam ht).ne'
  · rw [scaleCondPDF2_def, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hs,
      scaled_betaPDFReal_eq_ite (add_pos hα₁ hα₂) (lt_min zero_lt_one (div_pos ht hlam)),
      ite_eq_right_iff.mpr fun h ↦ absurd h.1 hs]
/-- Explicit piecewise formula for the conditional p.d.f. of `Z₂` given `D = t`. -/
theorem scaleCondPDF2_bivariatePowerZeroPDF_eq_ite {α₁ α₂ lam t : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hlam : 0 < lam) (ht : 0 < t) (s : ℝ) :
    scaleCondPDF2 (bivariatePowerZeroPDF α₁ α₂) lam t s =
      if 0 < s ∧ s < min 1 (t / lam) then
        (α₁ + α₂) * s ^ (α₁ + α₂ - 1) / (min 1 (t / lam)) ^ (α₁ + α₂) else 0 := by
  rw [scaleCondPDF2_bivariatePowerZeroPDF_eq hα₁ hα₂ hlam ht,
    scaled_betaPDFReal_eq_ite (add_pos hα₁ hα₂) (lt_min zero_lt_one (div_pos ht hlam))]
/-- Conditional law of `Z₁` given `D = t` is `Beta(α₁ + α₂, 1)` scaled by `min 1 (λ / t)`. -/
theorem scaleCondMeasure1_bivariatePowerZeroPDF_eq {α₁ α₂ lam t : ℝ} (hα₁ : 0 < α₁)
    (hα₂ : 0 < α₂) (hlam : 0 < lam) (ht : 0 < t) :
    scaleCondMeasure1 (bivariatePowerZeroPDF α₁ α₂) lam t =
      (betaMeasure (α₁ + α₂) 1).map (min 1 (lam / t) * ·) := by
  rw [scaleCondMeasure1_def,
    map_mul_betaMeasure_one_right_eq_withDensity (lt_min zero_lt_one (div_pos hlam ht))]
  exact congrArg volume.withDensity (funext fun s ↦
    congrArg ENNReal.ofReal (scaleCondPDF1_bivariatePowerZeroPDF_eq hα₁ hα₂ hlam ht s))
/-- Conditional law of `Z₂` given `D = t` is `Beta(α₁ + α₂, 1)` scaled by `min 1 (t / λ)`. -/
theorem scaleCondMeasure2_bivariatePowerZeroPDF_eq {α₁ α₂ lam t : ℝ} (hα₁ : 0 < α₁)
    (hα₂ : 0 < α₂) (hlam : 0 < lam) (ht : 0 < t) :
    scaleCondMeasure2 (bivariatePowerZeroPDF α₁ α₂) lam t =
      (betaMeasure (α₁ + α₂) 1).map (min 1 (t / lam) * ·) := by
  rw [scaleCondMeasure2_def,
    map_mul_betaMeasure_one_right_eq_withDensity (lt_min zero_lt_one (div_pos ht hlam))]
  exact congrArg volume.withDensity (funext fun s ↦
    congrArg ENNReal.ofReal (scaleCondPDF2_bivariatePowerZeroPDF_eq hα₁ hα₂ hlam ht s))
/-- Conditional median `m_λ^{(1)}(t)` of `Z₁` given `D = t`. -/
theorem scaleCondMedian1_bivariatePowerZeroPDF_eq {α₁ α₂ lam t : ℝ} (hα₁ : 0 < α₁)
    (hα₂ : 0 < α₂) (hlam : 0 < lam) (ht : 0 < t) :
    scaleCondMedian1 (bivariatePowerZeroPDF α₁ α₂) lam t =
      (2 : ℝ) ^ (-(α₁ + α₂)⁻¹) * min 1 (lam / t) := by
  have _ := isProbabilityMeasureBeta (add_pos hα₁ hα₂) zero_lt_one
  rw [scaleCondMedian1_def, scaleCondMeasure1_bivariatePowerZeroPDF_eq hα₁ hα₂ hlam ht,
    Measure.quantile_map_const_mul (le_min zero_le_one (div_nonneg hlam.le ht.le))
      (by norm_num) (by norm_num), quantile_betaMeasure_one_right_half (add_pos hα₁ hα₂), mul_comm]
/-- Conditional median `m_λ^{(2)}(t)` of `Z₂` given `D = t`. -/
theorem scaleCondMedian2_bivariatePowerZeroPDF_eq {α₁ α₂ lam t : ℝ} (hα₁ : 0 < α₁)
    (hα₂ : 0 < α₂) (hlam : 0 < lam) (ht : 0 < t) :
    scaleCondMedian2 (bivariatePowerZeroPDF α₁ α₂) lam t =
      (2 : ℝ) ^ (-(α₁ + α₂)⁻¹) * min 1 (t / lam) := by
  have _ := isProbabilityMeasureBeta (add_pos hα₁ hα₂) zero_lt_one
  rw [scaleCondMedian2_def, scaleCondMeasure2_bivariatePowerZeroPDF_eq hα₁ hα₂ hlam ht,
    Measure.quantile_map_const_mul (le_min zero_le_one (div_nonneg ht.le hlam.le))
      (by norm_num) (by norm_num), quantile_betaMeasure_one_right_half (add_pos hα₁ hα₂), mul_comm]
/-- For fixed `t > 0`, `scaleCondMedian1` is monotone in `λ > 0`. -/
theorem monotoneOn_scaleCondMedian1_bivariatePowerZeroPDF {α₁ α₂ t : ℝ} (hα₁ : 0 < α₁)
    (hα₂ : 0 < α₂) (ht : 0 < t) :
    MonotoneOn (fun lam ↦ scaleCondMedian1 (bivariatePowerZeroPDF α₁ α₂) lam t) (Ioi 0) := by
  intro l₁ hl₁ l₂ hl₂ hle; dsimp only
  rw [scaleCondMedian1_bivariatePowerZeroPDF_eq hα₁ hα₂ hl₁ ht,
    scaleCondMedian1_bivariatePowerZeroPDF_eq hα₁ hα₂ hl₂ ht]; gcongr
/-- For fixed `t > 0`, `scaleCondMedian2` is antitone in `λ > 0`. -/
theorem antitoneOn_scaleCondMedian2_bivariatePowerZeroPDF {α₁ α₂ t : ℝ} (hα₁ : 0 < α₁)
    (hα₂ : 0 < α₂) (ht : 0 < t) :
    AntitoneOn (fun lam ↦ scaleCondMedian2 (bivariatePowerZeroPDF α₁ α₂) lam t) (Ioi 0) := by
  intro l₁ hl₁ l₂ hl₂ hle; dsimp only
  rw [scaleCondMedian2_bivariatePowerZeroPDF_eq hα₁ hα₂ hl₁ ht,
    scaleCondMedian2_bivariatePowerZeroPDF_eq hα₁ hα₂ hl₂ ht]; gcongr
/-- As `λ → ∞`, `scaleCondMedian1` tends to `2 ^ (-(α₁ + α₂)⁻¹)`. -/
theorem tendsto_scaleCondMedian1_bivariatePowerZeroPDF_atTop {α₁ α₂ t : ℝ} (hα₁ : 0 < α₁)
    (hα₂ : 0 < α₂) (ht : 0 < t) :
    Tendsto (fun lam ↦ scaleCondMedian1 (bivariatePowerZeroPDF α₁ α₂) lam t) atTop
      (𝓝 ((2 : ℝ) ^ (-(α₁ + α₂)⁻¹))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop t] with lam hlam
  rw [scaleCondMedian1_bivariatePowerZeroPDF_eq hα₁ hα₂ (ht.trans_le hlam) ht,
    min_eq_left ((one_le_div ht).2 hlam), mul_one]
/-- As `λ → ∞`, `scaleCondMedian2` tends to `0`. -/
theorem tendsto_scaleCondMedian2_bivariatePowerZeroPDF_atTop {α₁ α₂ t : ℝ} (hα₁ : 0 < α₁)
    (hα₂ : 0 < α₂) (ht : 0 < t) :
    Tendsto (fun lam ↦ scaleCondMedian2 (bivariatePowerZeroPDF α₁ α₂) lam t) atTop (𝓝 0) := by
  have htend : Tendsto (fun lam : ℝ ↦ (2 : ℝ) ^ (-(α₁ + α₂)⁻¹) * (t / lam)) atTop (𝓝 0) := by
    simpa only [mul_zero, id_eq] using
      (tendsto_const_nhds.div_atTop tendsto_id).const_mul ((2 : ℝ) ^ (-(α₁ + α₂)⁻¹))
  refine htend.congr' ?_
  filter_upwards [eventually_ge_atTop t] with lam hlam
  rw [scaleCondMedian2_bivariatePowerZeroPDF_eq hα₁ hα₂ (ht.trans_le hlam) ht,
    min_eq_right ((div_le_one (ht.trans_le hlam)).2 hlam)]
/-- `scaleCondMeasure1` satisfies `HasStrictMedianNeighborhood` at `scaleCondMedian1`. -/
theorem hasStrictMedianNeighborhood_scaleCondMeasure1_bivariatePowerZeroPDF {α₁ α₂ lam t : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam : 0 < lam) (ht : 0 < t) :
    HasStrictMedianNeighborhood (scaleCondMeasure1 (bivariatePowerZeroPDF α₁ α₂) lam t)
      (scaleCondMedian1 (bivariatePowerZeroPDF α₁ α₂) lam t) := by
  rw [scaleCondMeasure1_bivariatePowerZeroPDF_eq hα₁ hα₂ hlam ht,
    map_mul_betaMeasure_one_right_eq_withDensity (lt_min zero_lt_one (div_pos hlam ht)),
    scaleCondMedian1_bivariatePowerZeroPDF_eq hα₁ hα₂ hlam ht]
  exact hasStrictMedianNeighborhood_scaled_beta (add_pos hα₁ hα₂)
    (lt_min zero_lt_one (div_pos hlam ht))
/-- `scaleCondMeasure2` satisfies `HasStrictMedianNeighborhood` at `scaleCondMedian2`. -/
theorem hasStrictMedianNeighborhood_scaleCondMeasure2_bivariatePowerZeroPDF {α₁ α₂ lam t : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam : 0 < lam) (ht : 0 < t) :
    HasStrictMedianNeighborhood (scaleCondMeasure2 (bivariatePowerZeroPDF α₁ α₂) lam t)
      (scaleCondMedian2 (bivariatePowerZeroPDF α₁ α₂) lam t) := by
  rw [scaleCondMeasure2_bivariatePowerZeroPDF_eq hα₁ hα₂ hlam ht,
    map_mul_betaMeasure_one_right_eq_withDensity (lt_min zero_lt_one (div_pos ht hlam)),
    scaleCondMedian2_bivariatePowerZeroPDF_eq hα₁ hα₂ hlam ht]
  exact hasStrictMedianNeighborhood_scaled_beta (add_pos hα₁ hα₂)
    (lt_min zero_lt_one (div_pos ht hlam))
/-- Every nondegenerate open interval `(a, b) ⊆ (0, ∞)` receives strictly positive probability
under `D = X₂ / X₁`. -/
theorem bivariateScale_bivariatePowerZeroPDF_ratio_Ioo_pos {α₁ α₂ : ℝ} (hα₁ : 0 < α₁)
    (hα₂ : 0 < α₂) {θ : ℝ × ℝ} (hθ : 0 < θ.1 ∧ 0 < θ.2) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    0 < (bivariateScaleMeasure (bivariatePowerZeroPDF α₁ α₂) θ).real
      {p | p.2 / p.1 ∈ Ioo a b} := by
  have hd := isBivariatePosDensity_bivariatePowerZeroPDF hα₁ hα₂
  have hlam : 0 < θ.2 / θ.1 := div_pos hθ.2 hθ.1
  have hIoo : Ioo a b ⊆ Ioi (0 : ℝ) := fun _ hx ↦ ha.trans_lt hx.1
  rw [bivariateScale_ratio_measureReal_eq hd hθ measurableSet_Ioo, inter_eq_right.2 hIoo]
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun t ↦ scaleDiffPDF_nonneg hd.nonneg _ t)
    ((integrableOn_scaleDiffPDF hd hlam).mono_set hIoo)).2 ?_
  exact lt_of_lt_of_le (by simp [hab]) (measure_mono fun x hx ↦
    ⟨(scaleDiffPDF_bivariatePowerZeroPDF_pos hα₁ hα₂ hlam (hIoo hx)).ne', hx⟩)

private lemma power_ratio_compl_lt_one {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {θ : ℝ × ℝ} (hθ : θ ∈ orderedScaleSet) {S : Set (ℝ × ℝ)} (hSm : MeasurableSet S)
    {b : ℝ} (hb : 0 < b) (hsub : {p : ℝ × ℝ | p.2 / p.1 ∈ Ioo 0 b} ⊆ Sᶜ) :
    (bivariateScaleMeasure (bivariatePowerZeroPDF α₁ α₂) θ).real S < 1 := by
  have hd := isBivariatePosDensity_bivariatePowerZeroPDF hα₁ hα₂
  have hθ' := mem_orderedScaleSet_iff.1 hθ
  have hθ0 : 0 < θ.1 ∧ 0 < θ.2 := ⟨hθ'.1, hθ'.1.trans_le hθ'.2⟩
  have _ := isProbabilityMeasure_bivariateScaleMeasure hd hθ0
  have hcompl := probReal_compl_eq_one_sub
    (μ := bivariateScaleMeasure (bivariatePowerZeroPDF α₁ α₂) θ) hSm
  have hpos := bivariateScale_bivariatePowerZeroPDF_ratio_Ioo_pos hα₁ hα₂ hθ0 le_rfl hb
  linarith [measureReal_mono (μ := bivariateScaleMeasure (bivariatePowerZeroPDF α₁ α₂) θ) hsub]
private lemma genPitmanNearness_congr_left_ae {Ω Θ : Type*} [MeasurableSpace Ω]
    {P : Θ → Measure Ω} {L : Θ → ℝ → ℝ} {δ₁ δ₁' δ₂ : Ω → ℝ} {θ : Θ} (h : δ₁ =ᵐ[P θ] δ₁') :
    genPitmanNearness P L δ₁ δ₂ θ = genPitmanNearness P L δ₁' δ₂ θ := by
  rw [genPitmanNearness_def, genPitmanNearness_def]
  have h1 : {x | L θ (δ₁ x) < L θ (δ₂ x)} =ᵐ[P θ] {x | L θ (δ₁' x) < L θ (δ₂ x)} :=
    h.mono fun _ hx ↦ by simp [hx]
  have h2 : {x | L θ (δ₁ x) = L θ (δ₂ x)} =ᵐ[P θ] {x | L θ (δ₁' x) = L θ (δ₂ x)} :=
    h.mono fun _ hx ↦ by simp [hx]
  rw [measureReal_congr h1, measureReal_congr h2]
private lemma power_rpow_sum_lt_fst {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    (2 : ℝ) ^ (α₁ + α₂)⁻¹ < (2 : ℝ) ^ α₁⁻¹ :=
  Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
    ((inv_lt_inv₀ (add_pos hα₁ hα₂) hα₁).2 (lt_add_of_pos_right α₁ hα₂))
private lemma power_rpow_sum_lt_snd {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    (2 : ℝ) ^ (α₁ + α₂)⁻¹ < (2 : ℝ) ^ α₂⁻¹ :=
  Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
    ((inv_lt_inv₀ (add_pos hα₁ hα₂) hα₂).2 (lt_add_of_pos_left α₂ hα₁))
private lemma power_cut1_mul {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    (2 : ℝ) ^ (α₁ + α₂)⁻¹ * (2 : ℝ) ^ (α₂ / (α₁ * (α₁ + α₂))) = (2 : ℝ) ^ α₁⁻¹ := by
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1
  field_simp [hα₁.ne', (add_pos hα₁ hα₂).ne']
private lemma power_cut2_mul {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    (2 : ℝ) ^ (α₁ + α₂)⁻¹ * ((2 : ℝ) ^ (-(α₁ / (α₂ * (α₁ + α₂)))))⁻¹ = (2 : ℝ) ^ α₂⁻¹ := by
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1
  field_simp [hα₂.ne', (add_pos hα₁ hα₂).ne']; ring
private lemma power_inv_u {α₁ α₂ t : ℝ} (ht : 0 < t) :
    1 / ((2 : ℝ) ^ (-(α₁ + α₂)⁻¹) * min 1 t) = (2 : ℝ) ^ (α₁ + α₂)⁻¹ * max 1 t⁻¹ := by
  rw [one_div, mul_inv, Real.rpow_neg (by norm_num), inv_inv]; congr 1
  rcases le_or_gt t 1 with ht1 | ht1
  · rw [min_eq_right ht1, max_eq_right ((one_le_inv₀ ht).2 ht1)]
  · rw [min_eq_left ht1.le, inv_one, max_eq_left ((inv_le_one₀ (zero_lt_one.trans ht1)).2 ht1.le)]
private lemma power_bivariate_pnsee_nearest {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (b : Bool)
    {W : ℝ → ℝ} (hW : IsGeneralScaleLoss W) (hWc : ContinuousAt W 1) :
    IsGenPitmanNearest (bivariateScaleMeasure (bivariatePowerZeroPDF α₁ α₂))
      (fun θ a ↦ W (a / cond b θ.2 θ.1)) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))
      {fun p : ℝ × ℝ ↦ c * cond b p.2 p.1 | c > 0}
      (fun p ↦ (2 : ℝ) ^ (cond b α₂ α₁)⁻¹ * cond b p.2 p.1) := by
  have _ := isProbabilityMeasureBeta hα₁ zero_lt_one
  have _ := isProbabilityMeasureBeta hα₂ zero_lt_one
  have hαb : 0 < cond b α₂ α₁ := by cases b <;> [exact hα₁; exact hα₂]
  have h1d := (isGenPitmanNearest_iff ..).1 (powerPNSEE_isGenPitmanNearest_const hαb hW hWc)
  have hpre : ∀ {θ : ℝ × ℝ}, 0 < θ.1 ∧ 0 < θ.2 → ∀ S : Set ℝ,
      bivariateScaleMeasure (bivariatePowerZeroPDF α₁ α₂) θ {p | cond b p.2 p.1 ∈ S} =
        ((betaMeasure (cond b α₂ α₁) 1).map (fun z ↦ cond b θ.2 θ.1 * z)) S := fun {θ} hθ S ↦ by
    let e : ℝ × ℝ ≃ᵐ ℝ × ℝ := ((Homeomorph.mulLeft₀ θ.1 hθ.1.ne').prodCongr
      (Homeomorph.mulLeft₀ θ.2 hθ.2.ne')).toMeasurableEquiv
    rw [bivariateScaleMeasure_bivariatePowerZeroPDF_eq_map hα₁ hθ,
      show (fun z : ℝ × ℝ ↦ (θ.1 * z.1, θ.2 * z.2)) = e from rfl, e.map_apply]
    cases b <;> simp only [Bool.cond_false, Bool.cond_true]
    · let e₁ : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ θ.1 hθ.1.ne').toMeasurableEquiv
      rw [show e ⁻¹' {p : ℝ × ℝ | p.1 ∈ S} = (e₁ ⁻¹' S) ×ˢ univ from by ext p; simp [e, e₁],
        Measure.prod_prod, measure_univ, mul_one, show (fun z : ℝ ↦ θ.1 * z) = e₁ from rfl,
        e₁.map_apply]
    · let e₂ : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ θ.2 hθ.2.ne').toMeasurableEquiv
      rw [show e ⁻¹' {p : ℝ × ℝ | p.2 ∈ S} = univ ×ˢ (e₂ ⁻¹' S) from by ext p; simp [e, e₂],
        Measure.prod_prod, measure_univ, one_mul, show (fun z : ℝ ↦ θ.2 * z) = e₂ from rfl,
        e₂.map_apply]
  rw [isGenPitmanNearest_iff]
  refine ⟨⟨(2 : ℝ) ^ (cond b α₂ α₁)⁻¹, Real.rpow_pos_of_pos (by norm_num) _, rfl⟩, ?_⟩
  rintro _ ⟨c, hc, rfl⟩; have h1c := h1d.2 (fun y ↦ c * y) ⟨c, hc, rfl⟩
  have hgpn : ∀ θ ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
      genPitmanNearness (bivariateScaleMeasure (bivariatePowerZeroPDF α₁ α₂))
        (fun θ a ↦ W (a / cond b θ.2 θ.1))
        (fun p ↦ (2 : ℝ) ^ (cond b α₂ α₁)⁻¹ * cond b p.2 p.1) (fun p ↦ c * cond b p.2 p.1) θ =
      genPitmanNearness (fun t ↦ (betaMeasure (cond b α₂ α₁) 1).map (fun z ↦ t * z))
        (fun t a ↦ W (a / t)) (fun y ↦ (2 : ℝ) ^ (cond b α₂ α₁)⁻¹ * y) (fun y ↦ c * y)
        (cond b θ.2 θ.1) := fun θ hθ ↦ by
    rw [genPitmanNearness_def, genPitmanNearness_def, measureReal_def, measureReal_def,
      measureReal_def, measureReal_def,
      ← hpre hθ {y | W ((2 : ℝ) ^ (cond b α₂ α₁)⁻¹ * y / cond b θ.2 θ.1) <
        W (c * y / cond b θ.2 θ.1)},
      ← hpre hθ {y | W ((2 : ℝ) ^ (cond b α₂ α₁)⁻¹ * y / cond b θ.2 θ.1) =
        W (c * y / cond b θ.2 θ.1)}]; rfl
  have hθb : ∀ {θ : ℝ × ℝ}, θ ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) → cond b θ.2 θ.1 ∈ Ioi (0 : ℝ) :=
    fun hθ ↦ by cases b <;> [exact hθ.1; exact hθ.2]
  refine ⟨fun θ hθ ↦ by rw [hgpn θ hθ]; exact h1c.1 _ (hθb hθ), fun ⟨θ, hθ, hne⟩ ↦ ?_⟩
  have hne' : ((betaMeasure (cond b α₂ α₁) 1).map (fun z ↦ cond b θ.2 θ.1 * z))
      {y | (2 : ℝ) ^ (cond b α₂ α₁)⁻¹ * y ≠ c * y} ≠ 0 := by rwa [← hpre hθ]
  obtain ⟨t, ht, hgt⟩ := h1c.2 ⟨cond b θ.2 θ.1, hθb hθ, hne'⟩
  have hpt : cond b (1, t) (t, 1) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
    cases b <;> [exact ⟨ht, zero_lt_one⟩; exact ⟨zero_lt_one, ht⟩]
  refine ⟨cond b (1, t) (t, 1), hpt, ?_⟩
  rw [hgpn _ hpt]; rwa [show cond b (cond b (1, t) (t, 1)).2 (cond b (1, t) (t, 1)).1 = t by
    cases b <;> rfl]

end PowerDensityAndQuantiles

section Example4_1_2

/-- Unrestricted Pitman-nearest scale equivariant estimator (`PNSEE`) for `θ₁`. -/
def powerEst1PNSEE (α₁ : ℝ) (p : ℝ × ℝ) : ℝ := (2 : ℝ) ^ α₁⁻¹ * p.1
/-- Function-level unfolding lemma for `powerEst1PNSEE`. -/
theorem powerEst1PNSEE_def (α₁ : ℝ) : powerEst1PNSEE α₁ = fun p ↦ (2 : ℝ) ^ α₁⁻¹ * p.1 := by rfl
/-- Pointwise unfolding lemma for `powerEst1PNSEE`. -/
@[simp] theorem powerEst1PNSEE_apply (α₁ : ℝ) (p : ℝ × ℝ) :
    powerEst1PNSEE α₁ p = (2 : ℝ) ^ α₁⁻¹ * p.1 := by rfl
/-- Improved shrinkage estimator `δ_{1,PNSEE}^*` dominating `powerEst1PNSEE` under `0 < θ₁ ≤ θ₂`. -/
def powerEst1PNSEEStar (α₁ α₂ : ℝ) (p : ℝ × ℝ) : ℝ :=
  min ((2 : ℝ) ^ (α₁ + α₂)⁻¹ * max 1 (p.2 / p.1)) ((2 : ℝ) ^ α₁⁻¹) * p.1
/-- Function-level unfolding lemma for `powerEst1PNSEEStar`. -/
theorem powerEst1PNSEEStar_def (α₁ α₂ : ℝ) :
    powerEst1PNSEEStar α₁ α₂ =
      fun p ↦ min ((2 : ℝ) ^ (α₁ + α₂)⁻¹ * max 1 (p.2 / p.1)) ((2 : ℝ) ^ α₁⁻¹) * p.1 := by rfl
/-- Pointwise unfolding lemma for `powerEst1PNSEEStar`. -/
@[simp] theorem powerEst1PNSEEStar_apply (α₁ α₂ : ℝ) (p : ℝ × ℝ) :
    powerEst1PNSEEStar α₁ α₂ p =
      min ((2 : ℝ) ^ (α₁ + α₂)⁻¹ * max 1 (p.2 / p.1)) ((2 : ℝ) ^ α₁⁻¹) * p.1 := by rfl
/-- Two-sided clamp identity for `powerEst1PNSEEStar` (`Paper4.tex` L885). -/
theorem powerEst1PNSEEStar_eq_max_min {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (p : ℝ × ℝ) :
    powerEst1PNSEEStar α₁ α₂ p =
      max ((2 : ℝ) ^ (α₁ + α₂)⁻¹)
        (min ((2 : ℝ) ^ (α₁ + α₂)⁻¹ * max 1 (p.2 / p.1)) ((2 : ℝ) ^ α₁⁻¹)) * p.1 := by
  rw [powerEst1PNSEEStar_apply]
  have h1 : (2 : ℝ) ^ (α₁ + α₂)⁻¹ ≤ (2 : ℝ) ^ (α₁ + α₂)⁻¹ * max 1 (p.2 / p.1) :=
    le_mul_of_one_le_right (Real.rpow_pos_of_pos (by norm_num) _).le (le_max_left _ _)
  rw [max_eq_right (le_min h1 (power_rpow_sum_lt_fst hα₁ hα₂).le)]
/-- Three-branch piecewise representation of `powerEst1PNSEEStar` for `0 < p.1`
(`Paper4.tex` L886). -/
theorem powerEst1PNSEEStar_eq_piecewise {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) {p : ℝ × ℝ}
    (hp1 : 0 < p.1) :
    powerEst1PNSEEStar α₁ α₂ p =
      if p.2 / p.1 < 1 then (2 : ℝ) ^ (α₁ + α₂)⁻¹ * p.1
      else if p.2 / p.1 < (2 : ℝ) ^ (α₂ / (α₁ * (α₁ + α₂))) then (2 : ℝ) ^ (α₁ + α₂)⁻¹ * p.2
      else (2 : ℝ) ^ α₁⁻¹ * p.1 := by
  rw [powerEst1PNSEEStar_apply]
  have hbase : 0 < (2 : ℝ) ^ (α₁ + α₂)⁻¹ := Real.rpow_pos_of_pos (by norm_num) _
  split_ifs with h1 h2
  · rw [max_eq_left h1.le, mul_one, min_eq_left (power_rpow_sum_lt_fst hα₁ hα₂).le]
  · rw [max_eq_right (not_lt.1 h1), min_eq_left]
    · rw [mul_assoc, div_mul_cancel₀ _ hp1.ne']
    · rw [← power_cut1_mul hα₁ hα₂]; exact (mul_lt_mul_of_pos_left h2 hbase).le
  · rw [max_eq_right (not_lt.1 h1), min_eq_right ((power_cut1_mul hα₁ hα₂).symm.trans_le
      (mul_le_mul_of_nonneg_left (not_lt.1 h2) hbase.le))]
/-- Unrestricted `PNSEE` optimality of `powerEst1PNSEE α₁` for `θ₁` in the bivariate power-law
scale model. -/
theorem powerEst1PNSEE_isGenPitmanNearest {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {W : ℝ → ℝ} (hW : IsGeneralScaleLoss W) (hWc : ContinuousAt W 1) :
    IsGenPitmanNearest (bivariateScaleMeasure (bivariatePowerZeroPDF α₁ α₂))
      (fun θ a ↦ W (a / θ.1)) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))
      {fun p : ℝ × ℝ ↦ c * p.1 | c > 0} (powerEst1PNSEE α₁) :=
  power_bivariate_pnsee_nearest hα₁ hα₂ false hW hWc
/-- **Example 4.1.2 (ii)** (repaired cutoff `<` vs `≥` per Erratum 5): any measurable intermediate
multiplier `ψ₁₀` with `2 ^ (α₁ + α₂)⁻¹ * max 1 t ≤ ψ₁₀ t < 2 ^ α₁⁻¹` for
`0 < t < 2 ^ (α₂ / (α₁ * (α₁ + α₂)))` and `ψ₁₀ t = 2 ^ α₁⁻¹` for
`t ≥ 2 ^ (α₂ / (α₁ * (α₁ + α₂)))` yields an estimator uniformly strictly `GPN`-nearer to `θ₁` than
`powerEst1PNSEE α₁`. -/
theorem powerEst1_intermediate_nearer_pnsee {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {W : ℝ → ℝ} (hW : IsGeneralScaleLoss W) (hWc : ContinuousAt W 1) {ψ₁₀ : ℝ → ℝ}
    (hψ₁₀ : Measurable ψ₁₀)
    (hlt : ∀ t > 0, t < (2 : ℝ) ^ (α₂ / (α₁ * (α₁ + α₂))) →
      (2 : ℝ) ^ (α₁ + α₂)⁻¹ * max 1 t ≤ ψ₁₀ t ∧ ψ₁₀ t < (2 : ℝ) ^ α₁⁻¹)
    (hge : ∀ t ≥ (2 : ℝ) ^ (α₂ / (α₁ * (α₁ + α₂))), ψ₁₀ t = (2 : ℝ) ^ α₁⁻¹) :
    IsGenPitmanNearerEverywhere (bivariateScaleMeasure (bivariatePowerZeroPDF α₁ α₂))
      (fun θ a ↦ W (a / θ.1)) orderedScaleSet
      (fun p ↦ ψ₁₀ (p.2 / p.1) * p.1) (powerEst1PNSEE α₁) := by
  have hd := isBivariatePosDensity_bivariatePowerZeroPDF hα₁ hα₂
  let l : ℝ → ℝ := fun t ↦ (2 : ℝ) ^ (-(α₁ + α₂)⁻¹) * min 1 (1 / t)
  have hl_m : Measurable l :=
    measurable_const.mul (measurable_const.min (measurable_const.div measurable_id))
  have hbase : 0 < (2 : ℝ) ^ (α₁ + α₂)⁻¹ := Real.rpow_pos_of_pos (by norm_num) _
  have hpsi1_pos : 0 < (2 : ℝ) ^ α₁⁻¹ := Real.rpow_pos_of_pos (by norm_num) _
  have hcut1_gt : 1 < (2 : ℝ) ^ (α₂ / (α₁ * (α₁ + α₂))) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (by positivity : (0 : ℝ) < α₂ / (α₁ * (α₁ + α₂)))
  have hinv_l : ∀ t > 0, 1 / l t = (2 : ℝ) ^ (α₁ + α₂)⁻¹ * max 1 t := fun t ht ↦ by
    dsimp [l]; rw [one_div, mul_inv, Real.rpow_neg (by norm_num), inv_inv]; congr 1
    rcases le_or_gt t 1 with ht1 | ht1
    · rw [max_eq_left ht1, min_eq_left ((one_le_div ht).2 ht1), inv_one]
    · rw [max_eq_right ht1.le, min_eq_right ((div_le_one ht).2 ht1.le), one_div, inv_inv]
  have hlt_iff : ∀ t > 0, 1 / l t < (2 : ℝ) ^ α₁⁻¹ ↔
      t < (2 : ℝ) ^ (α₂ / (α₁ * (α₁ + α₂))) := fun t ht ↦ by
    rw [hinv_l t ht, ← power_cut1_mul hα₁ hα₂, mul_lt_mul_iff_right₀ hbase, max_lt_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hcut1_gt, h⟩⟩
  refine scale_first_cor_lower hd hW hWc
    (fun lam hlam t ht _ ↦ hasStrictMedianNeighborhood_scaleCondMeasure1_bivariatePowerZeroPDF
      hα₁ hα₂ (zero_lt_one.trans_le hlam) ht)
    (fun t ht ↦ by
      rcases lt_or_ge t ((2 : ℝ) ^ (α₂ / (α₁ * (α₁ + α₂)))) with h | h
      · exact (mul_pos hbase (lt_max_of_lt_left zero_lt_one)).trans_le (hlt t ht h).1
      · rw [hge t h]; exact hpsi1_pos)
    (fun _ _ ↦ hpsi1_pos)
    (fun t ht ↦ mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (lt_min zero_lt_one (one_div_pos.2 ht)))
    hψ₁₀ measurable_const hl_m
    (fun lam hlam t ht _ ↦ by
      rw [scaleCondMedian1_bivariatePowerZeroPDF_eq hα₁ hα₂ (zero_lt_one.trans_le hlam) ht]; gcongr)
    (fun t ht h ↦ by rw [hinv_l t ht]; exact hlt t ht ((hlt_iff t ht).1 h))
    (fun t ht h ↦ hge t (not_lt.1 ((hlt_iff t ht).not.1 (not_lt.2 h))))
    fun θ hθ ↦ power_ratio_compl_lt_one hα₁ hα₂ hθ
      (measurableSet_le measurable_const
        (measurable_const.div (hl_m.comp (measurable_snd.div measurable_fst))))
      (zero_lt_one.trans hcut1_gt) fun p hp ↦ not_le.2 ((hlt_iff (p.2 / p.1) hp.1).2 hp.2)
/-- **Example 4.1.2 (i)**: `powerEst1PNSEEStar` is uniformly strictly generalized Pitman nearer
to `θ₁` than `powerEst1PNSEE` on `orderedScaleSet`. -/
theorem powerEst1PNSEEStar_nearer_pnsee {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {W : ℝ → ℝ} (hW : IsGeneralScaleLoss W) (hWc : ContinuousAt W 1) :
    IsGenPitmanNearerEverywhere (bivariateScaleMeasure (bivariatePowerZeroPDF α₁ α₂))
      (fun θ a ↦ W (a / θ.1)) orderedScaleSet
      (powerEst1PNSEEStar α₁ α₂) (powerEst1PNSEE α₁) := by
  let ψ₁₀ : ℝ → ℝ := fun t ↦ min ((2 : ℝ) ^ (α₁ + α₂)⁻¹ * max 1 t) ((2 : ℝ) ^ α₁⁻¹)
  have hbase : 0 < (2 : ℝ) ^ (α₁ + α₂)⁻¹ := Real.rpow_pos_of_pos (by norm_num) _
  have hcut1_gt : 1 < (2 : ℝ) ^ (α₂ / (α₁ * (α₁ + α₂))) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (by positivity : (0 : ℝ) < α₂ / (α₁ * (α₁ + α₂)))
  exact powerEst1_intermediate_nearer_pnsee hα₁ hα₂ hW hWc
    ((measurable_const.mul (measurable_const.max measurable_id)).min measurable_const :
      Measurable ψ₁₀)
    (fun t _ ht ↦ by
      have hlt : (2 : ℝ) ^ (α₁ + α₂)⁻¹ * max 1 t < (2 : ℝ) ^ α₁⁻¹ := by
        rw [← power_cut1_mul hα₁ hα₂]; exact mul_lt_mul_of_pos_left (max_lt hcut1_gt ht) hbase
      dsimp [ψ₁₀]; rw [min_eq_left hlt.le]; exact ⟨le_rfl, hlt⟩)
    (fun t ht ↦ by
      dsimp [ψ₁₀]
      rw [max_eq_right (hcut1_gt.le.trans ht), min_eq_right ((power_cut1_mul hα₁ hα₂).symm.trans_le
        (mul_le_mul_of_nonneg_left ht hbase.le))])

end Example4_1_2

section Example4_2_2

/-- Unrestricted Pitman-nearest scale equivariant estimator (`PNSEE`) for `θ₂`. -/
def powerEst2PNSEE (α₂ : ℝ) (p : ℝ × ℝ) : ℝ := (2 : ℝ) ^ α₂⁻¹ * p.2
/-- Function-level unfolding lemma for `powerEst2PNSEE`. -/
theorem powerEst2PNSEE_def (α₂ : ℝ) : powerEst2PNSEE α₂ = fun p ↦ (2 : ℝ) ^ α₂⁻¹ * p.2 := by rfl
/-- Pointwise unfolding lemma for `powerEst2PNSEE`. -/
@[simp] theorem powerEst2PNSEE_apply (α₂ : ℝ) (p : ℝ × ℝ) :
    powerEst2PNSEE α₂ p = (2 : ℝ) ^ α₂⁻¹ * p.2 := by rfl
/-- Improved shrinkage estimator `δ_{2,PNSEE}^*` dominating `powerEst2PNSEE` under `0 < θ₁ ≤ θ₂`. -/
def powerEst2PNSEEStar (α₁ α₂ : ℝ) (p : ℝ × ℝ) : ℝ :=
  max ((2 : ℝ) ^ (α₁ + α₂)⁻¹ * p.1) ((2 : ℝ) ^ α₂⁻¹ * p.2)
/-- Function-level unfolding lemma for `powerEst2PNSEEStar`. -/
theorem powerEst2PNSEEStar_def (α₁ α₂ : ℝ) :
    powerEst2PNSEEStar α₁ α₂ =
      fun p ↦ max ((2 : ℝ) ^ (α₁ + α₂)⁻¹ * p.1) ((2 : ℝ) ^ α₂⁻¹ * p.2) := by rfl
/-- Pointwise unfolding lemma for `powerEst2PNSEEStar`. -/
@[simp] theorem powerEst2PNSEEStar_apply (α₁ α₂ : ℝ) (p : ℝ × ℝ) :
    powerEst2PNSEEStar α₁ α₂ p =
      max ((2 : ℝ) ^ (α₁ + α₂)⁻¹ * p.1) ((2 : ℝ) ^ α₂⁻¹ * p.2) := by rfl
/-- Equivariant upper-clamp identity for `powerEst2PNSEEStar` whenever `0 < p.2`. -/
theorem powerEst2PNSEEStar_eq_max_mul {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) {p : ℝ × ℝ}
    (hp2 : 0 < p.2) :
    powerEst2PNSEEStar α₁ α₂ p =
      max ((2 : ℝ) ^ (α₁ + α₂)⁻¹ * max 1 (p.2 / p.1)⁻¹) ((2 : ℝ) ^ α₂⁻¹) * p.2 := by
  rw [powerEst2PNSEEStar_apply, max_mul_of_nonneg _ _ hp2.le, inv_div, mul_assoc,
    max_mul_of_nonneg _ _ hp2.le, one_mul, div_mul_cancel₀ _ hp2.ne',
    mul_max_of_nonneg _ _ (Real.rpow_pos_of_pos (by norm_num) _).le]
  have hlt : (2 : ℝ) ^ (α₁ + α₂)⁻¹ * p.2 ≤ (2 : ℝ) ^ α₂⁻¹ * p.2 :=
    mul_le_mul_of_nonneg_right (power_rpow_sum_lt_snd hα₁ hα₂).le hp2.le
  rw [max_comm ((2 : ℝ) ^ (α₁ + α₂)⁻¹ * p.2), max_assoc, max_eq_right hlt]
/-- Unrestricted `PNSEE` optimality of `powerEst2PNSEE α₂` for `θ₂` in the bivariate power-law
scale model. -/
theorem powerEst2PNSEE_isGenPitmanNearest {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {W : ℝ → ℝ} (hW : IsGeneralScaleLoss W) (hWc : ContinuousAt W 1) :
    IsGenPitmanNearest (bivariateScaleMeasure (bivariatePowerZeroPDF α₁ α₂))
      (fun θ a ↦ W (a / θ.2)) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))
      {fun p : ℝ × ℝ ↦ c * p.2 | c > 0} (powerEst2PNSEE α₂) :=
  power_bivariate_pnsee_nearest hα₁ hα₂ true hW hWc

private lemma power_u_hlt_iff {α₁ α₂ t : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (ht : 0 < t) :
    (2 : ℝ) ^ α₂⁻¹ < 1 / ((2 : ℝ) ^ (-(α₁ + α₂)⁻¹) * min 1 t) ↔
      t < (2 : ℝ) ^ (-(α₁ / (α₂ * (α₁ + α₂)))) := by
  have hbase : 0 < (2 : ℝ) ^ (α₁ + α₂)⁻¹ := Real.rpow_pos_of_pos (by norm_num) _
  have hcut2_pos : 0 < (2 : ℝ) ^ (-(α₁ / (α₂ * (α₁ + α₂)))) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hcut2_inv_gt : 1 < ((2 : ℝ) ^ (-(α₁ / (α₂ * (α₁ + α₂)))))⁻¹ := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
    simpa only [Real.rpow_zero] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (by positivity : (0 : ℝ) < α₁ / (α₂ * (α₁ + α₂)))
  rw [power_inv_u ht, ← power_cut2_mul hα₁ hα₂, mul_lt_mul_iff_right₀ hbase, lt_max_iff,
    or_iff_right (not_lt.2 hcut2_inv_gt.le), inv_lt_inv₀ hcut2_pos ht]
private lemma power_u_prob_lt_one {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) {θ : ℝ × ℝ}
    (hθ : θ ∈ orderedScaleSet) :
    (bivariateScaleMeasure (bivariatePowerZeroPDF α₁ α₂) θ).real
      {p | 1 / ((2 : ℝ) ^ (-(α₁ + α₂)⁻¹) * min 1 (p.2 / p.1)) ≤ (2 : ℝ) ^ α₂⁻¹} < 1 :=
  power_ratio_compl_lt_one hα₁ hα₂ hθ
    (measurableSet_le (measurable_const.div (measurable_const.mul
      (measurable_const.min (measurable_snd.div measurable_fst)))) measurable_const)
    (Real.rpow_pos_of_pos (by norm_num) _) fun p hp ↦
      not_le.2 ((power_u_hlt_iff hα₁ hα₂ hp.1).2 hp.2)

/-- **Example 4.2.2 (i)**: `powerEst2PNSEEStar` is uniformly strictly generalized Pitman nearer
to `θ₂` than `powerEst2PNSEE` on `orderedScaleSet`. -/
theorem powerEst2PNSEEStar_nearer_pnsee {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {W : ℝ → ℝ} (hW : IsGeneralScaleLoss W) (hWc : ContinuousAt W 1) :
    IsGenPitmanNearerEverywhere (bivariateScaleMeasure (bivariatePowerZeroPDF α₁ α₂))
      (fun θ a ↦ W (a / θ.2)) orderedScaleSet
      (powerEst2PNSEEStar α₁ α₂) (powerEst2PNSEE α₂) := by
  have hd := isBivariatePosDensity_bivariatePowerZeroPDF hα₁ hα₂
  let u : ℝ → ℝ := fun t ↦ (2 : ℝ) ^ (-(α₁ + α₂)⁻¹) * min 1 t
  have hdom := scale_second_shrinkage_upper hd hW hWc
    (fun lam hlam t ht _ ↦ hasStrictMedianNeighborhood_scaleCondMeasure2_bivariatePowerZeroPDF
      hα₁ hα₂ (zero_lt_one.trans_le hlam) ht)
    (ψ := fun _ ↦ (2 : ℝ) ^ α₂⁻¹) (u := u)
    (fun _ _ ↦ Real.rpow_pos_of_pos (by norm_num) _) measurable_const
    (measurable_const.mul (measurable_const.min measurable_id))
    (fun lam hlam t ht _ ↦ by
      rw [scaleCondMedian2_bivariatePowerZeroPDF_eq hα₁ hα₂ (zero_lt_one.trans_le hlam) ht]
      dsimp [u]; gcongr; exact div_le_self ht.le hlam)
    (fun θ hθ ↦ power_u_prob_lt_one hα₁ hα₂ hθ)
  rw [isGenPitmanNearerEverywhere_iff] at hdom ⊢
  intro θ hθ; have hθ' := mem_orderedScaleSet_iff.1 hθ
  have hae : (fun p : ℝ × ℝ ↦ max (1 / u (p.2 / p.1)) ((2 : ℝ) ^ α₂⁻¹) * p.2) =ᵐ[
      bivariateScaleMeasure (bivariatePowerZeroPDF α₁ α₂) θ] powerEst2PNSEEStar α₁ α₂ :=
    (ae_mem_pos_quadrant_bivariateScaleMeasure hd ⟨hθ'.1, hθ'.1.trans_le hθ'.2⟩).mono
      fun p hp ↦ by
        dsimp only [u]
        rw [power_inv_u (div_pos hp.2 hp.1), ← powerEst2PNSEEStar_eq_max_mul hα₁ hα₂ hp.2]
  rw [← genPitmanNearness_congr_left_ae hae]; exact hdom θ hθ
/-- **Example 4.2.2 (ii)** (repaired cutoff `<` vs `≥` per Erratum 5): any measurable intermediate
multiplier `ψ₂₀` with `2 ^ α₂⁻¹ < ψ₂₀ t ≤ 2 ^ (α₁ + α₂)⁻¹ * max 1 t⁻¹` for
`0 < t < 2 ^ (-(α₁ / (α₂ * (α₁ + α₂))))` and `ψ₂₀ t = 2 ^ α₂⁻¹` for
`t ≥ 2 ^ (-(α₁ / (α₂ * (α₁ + α₂))))` yields an estimator uniformly strictly `GPN`-nearer to `θ₂`
than `powerEst2PNSEE α₂`. -/
theorem powerEst2_intermediate_nearer_pnsee {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {W : ℝ → ℝ} (hW : IsGeneralScaleLoss W) (hWc : ContinuousAt W 1) {ψ₂₀ : ℝ → ℝ}
    (hψ₂₀ : Measurable ψ₂₀)
    (hlt : ∀ t > 0, t < (2 : ℝ) ^ (-(α₁ / (α₂ * (α₁ + α₂)))) →
      (2 : ℝ) ^ α₂⁻¹ < ψ₂₀ t ∧ ψ₂₀ t ≤ (2 : ℝ) ^ (α₁ + α₂)⁻¹ * max 1 t⁻¹)
    (hge : ∀ t ≥ (2 : ℝ) ^ (-(α₁ / (α₂ * (α₁ + α₂)))), ψ₂₀ t = (2 : ℝ) ^ α₂⁻¹) :
    IsGenPitmanNearerEverywhere (bivariateScaleMeasure (bivariatePowerZeroPDF α₁ α₂))
      (fun θ a ↦ W (a / θ.2)) orderedScaleSet
      (fun p ↦ ψ₂₀ (p.2 / p.1) * p.2) (powerEst2PNSEE α₂) := by
  have hd := isBivariatePosDensity_bivariatePowerZeroPDF hα₁ hα₂
  let u : ℝ → ℝ := fun t ↦ (2 : ℝ) ^ (-(α₁ + α₂)⁻¹) * min 1 t
  have hpsi2_pos : 0 < (2 : ℝ) ^ α₂⁻¹ := Real.rpow_pos_of_pos (by norm_num) _
  refine scale_second_cor_upper hd hW hWc
    (fun lam hlam t ht _ ↦ hasStrictMedianNeighborhood_scaleCondMeasure2_bivariatePowerZeroPDF
      hα₁ hα₂ (zero_lt_one.trans_le hlam) ht) (u := u)
    (fun t ht ↦ by
      rcases lt_or_ge t ((2 : ℝ) ^ (-(α₁ / (α₂ * (α₁ + α₂))))) with h | h
      · exact hpsi2_pos.trans (hlt t ht h).1
      · rw [hge t h]; exact hpsi2_pos)
    (fun _ _ ↦ hpsi2_pos) hψ₂₀ measurable_const
    (measurable_const.mul (measurable_const.min measurable_id))
    (fun lam hlam t ht _ ↦ by
      rw [scaleCondMedian2_bivariatePowerZeroPDF_eq hα₁ hα₂ (zero_lt_one.trans_le hlam) ht]
      dsimp [u]; gcongr; exact div_le_self ht.le hlam)
    (fun t ht h ↦ by
      rw [show 1 / u t = (2 : ℝ) ^ (α₁ + α₂)⁻¹ * max 1 t⁻¹ from power_inv_u ht]
      exact hlt t ht ((power_u_hlt_iff hα₁ hα₂ ht).1 h))
    (fun t ht h ↦ hge t (not_lt.1 ((power_u_hlt_iff hα₁ hα₂ ht).not.1 (not_lt.2 h))))
    (fun θ hθ ↦ power_u_prob_lt_one hα₁ hα₂ hθ)

end Example4_2_2

end Papers.arxiv_2209_10803

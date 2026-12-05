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

public import Papers.arxiv_2209_10803.LocationTheorems
public import Mathlib.Probability.Distributions.Exponential

import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Exponential.Quantile
import TauCeti.Probability.Quantile.Map

/-!
# Exponential Location Models: Examples 3.1.2 and 3.2.2

Formalization of Examples 3.1.2 and 3.2.2 in Garg and Misra (`arXiv:2209.10803`): independent
shifted exponential observations `(X₁, X₂)` with positive scales `σ₁, σ₂` and `θ₁ ≤ θ₂` under
generalized Pitman nearness (`GPN`).

## Main declarations

* `σHarm`, `σHarm_def`, `σHarm_pos`, `expRateSum`, `bivariateExpZeroPDF`,
  `bivariateLocationMeasure_bivariateExpZeroPDF_eq_map`, `locDiffPDF_bivariateExpZeroPDF_eq`,
  `locCondMedian1_bivariateExpZeroPDF_eq`, `locCondMedian2_bivariateExpZeroPDF_eq`.
* Example 3.1.2 (`θ₁`): `expEst1PNLEE`, `expEst1RMLE`, `expEst1PNLEEStar`, `expEst1RMLEStar`,
  `expEst1PNLEE_isGenPitmanNearest`, `expEst1PNLEEStar_nearer_pnlee`,
  `expEst1RMLEStar_nearer_rmle`, `expEst1_intermediate_nearer_pnlee`,
  `expEst1_intermediate_nearer_rmle`.
* Example 3.2.2 (`θ₂`): `expEst2PNLEE`, `expEst2RMLE`, `expEst2RMLEStar`, `expEst2PNLEEStar`,
  `expEst2PNLEE_isGenPitmanNearest`, `expEst2RMLEStar_nearer_rmle`,
  `expEst2PNLEEStar_nearer_pnlee`, `expEst2_intermediate_nearer_pnlee`.

## Source correspondence & errata

* `Paper4.tex` (`arXiv:2209.10803`): Example 3.1.2 (L429–454)
  and Example 3.2.2 (L614–632).
* Examples 3.1.2 `(iii)`–`(iv)` and 3.2.2 `(iii)` incorporate the strict boundary repairs noted
  in `README.md#formalization-notes` (and `ContinuousAt W 0` from Lemma 3.1).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2209_10803

section ExponentialDensityAndQuantiles

/-- Harmonic half-scale `σ₁ * σ₂ / (σ₁ + σ₂) = (σ₁⁻¹ + σ₂⁻¹)⁻¹`. -/
def σHarm (σ₁ σ₂ : ℝ) : ℝ := σ₁ * σ₂ / (σ₁ + σ₂)
/-- Unfolding lemma for `σHarm`. -/
theorem σHarm_def (σ₁ σ₂ : ℝ) : σHarm σ₁ σ₂ = σ₁ * σ₂ / (σ₁ + σ₂) := by rfl

/-- Sum of exponential rates `σ₁⁻¹ + σ₂⁻¹`. -/
def expRateSum (σ₁ σ₂ : ℝ) : ℝ := σ₁⁻¹ + σ₂⁻¹
/-- Unfolding lemma for `expRateSum`. -/
theorem expRateSum_def (σ₁ σ₂ : ℝ) : expRateSum σ₁ σ₂ = σ₁⁻¹ + σ₂⁻¹ := by rfl

/-- `σHarm σ₁ σ₂` is positive whenever `0 < σ₁` and `0 < σ₂`. -/
theorem σHarm_pos {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) : 0 < σHarm σ₁ σ₂ := by
  rw [σHarm_def]; positivity

/-- `expRateSum σ₁ σ₂` is positive whenever `0 < σ₁` and `0 < σ₂`. -/
theorem expRateSum_pos {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) : 0 < expRateSum σ₁ σ₂ := by
  rw [expRateSum_def]; positivity

/-- The reciprocal of `expRateSum σ₁ σ₂` is `σHarm σ₁ σ₂`. -/
theorem expRateSum_inv {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    (expRateSum σ₁ σ₂)⁻¹ = σHarm σ₁ σ₂ := by
  rw [expRateSum_def, σHarm_def]; field_simp; ring

private lemma σHarm_lt_fst {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) : σHarm σ₁ σ₂ < σ₁ := by
  rw [σHarm_def, div_lt_iff₀ (add_pos hσ₁ hσ₂)]; nlinarith
private lemma σHarm_lt_snd {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) : σHarm σ₁ σ₂ < σ₂ := by
  rw [σHarm_def, div_lt_iff₀ (add_pos hσ₁ hσ₂)]; nlinarith
private lemma sub_σHarm_fst {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    σ₁ - σHarm σ₁ σ₂ = σ₁ ^ 2 / (σ₁ + σ₂) := by
  rw [σHarm_def]; have h : σ₁ + σ₂ ≠ 0 := (add_pos hσ₁ hσ₂).ne'; field_simp; ring
private lemma sub_σHarm_snd {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    σ₂ - σHarm σ₁ σ₂ = σ₂ ^ 2 / (σ₁ + σ₂) := by
  rw [σHarm_def]; have h : σ₁ + σ₂ ≠ 0 := (add_pos hσ₁ hσ₂).ne'; field_simp; ring
private lemma exponentialPDFReal_eq_ite (r x : ℝ) :
    exponentialPDFReal r x = if 0 ≤ x then r * Real.exp (-(r * x)) else 0 := by
  rw [exponentialPDFReal, gammaPDFReal]
  simp only [rpow_one, Gamma_one, div_one, sub_self, rpow_zero, mul_one]
private lemma integral_exponentialPDFReal_eq_one {r : ℝ} (hr : 0 < r) :
    ∫ x : ℝ, exponentialPDFReal r x = 1 := by
  have _ := isProbabilityMeasure_expMeasure hr
  simpa using (TauCeti.Probability.integral_expMeasure_eq hr (fun _ ↦ (1 : ℝ))).symm

/-- Baseline bivariate density of independent exponentials with scale parameters `σ₁, σ₂`. -/
def bivariateExpZeroPDF (σ₁ σ₂ : ℝ) (p : ℝ × ℝ) : ℝ :=
  exponentialPDFReal σ₁⁻¹ p.1 * exponentialPDFReal σ₂⁻¹ p.2
/-- Function-level unfolding lemma for `bivariateExpZeroPDF`. -/
theorem bivariateExpZeroPDF_def (σ₁ σ₂ : ℝ) :
    bivariateExpZeroPDF σ₁ σ₂ =
      fun p ↦ exponentialPDFReal σ₁⁻¹ p.1 * exponentialPDFReal σ₂⁻¹ p.2 := by rfl
/-- Pointwise unfolding lemma for `bivariateExpZeroPDF`. -/
@[simp] theorem bivariateExpZeroPDF_apply (σ₁ σ₂ : ℝ) (p : ℝ × ℝ) :
    bivariateExpZeroPDF σ₁ σ₂ p =
      exponentialPDFReal σ₁⁻¹ p.1 * exponentialPDFReal σ₂⁻¹ p.2 := by rfl

/-- `bivariateExpZeroPDF σ₁ σ₂` is a bivariate Lebesgue probability density for `0 < σ₁, 0 < σ₂`. -/
theorem isBivariateDensity_bivariateExpZeroPDF {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    IsBivariateDensity (bivariateExpZeroPDF σ₁ σ₂) := by
  rw [isBivariateDensity_iff]
  refine ⟨fun p ↦ mul_nonneg (exponentialPDFReal_nonneg (inv_pos.2 hσ₁) p.1)
      (exponentialPDFReal_nonneg (inv_pos.2 hσ₂) p.2),
    ((measurable_exponentialPDFReal σ₁⁻¹).comp measurable_fst).mul
      ((measurable_exponentialPDFReal σ₂⁻¹).comp measurable_snd), ?_⟩
  simp_rw [bivariateExpZeroPDF_apply]
  rw [Measure.volume_eq_prod, integral_prod_mul,
    integral_exponentialPDFReal_eq_one (inv_pos.2 hσ₁),
    integral_exponentialPDFReal_eq_one (inv_pos.2 hσ₂), mul_one]

private lemma map_withDensity_of_measurePreserving {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {e : α ≃ᵐ α} (he : MeasurePreserving e μ μ)
    {ρ : α → ℝ≥0∞} (hρ : Measurable ρ) :
    (μ.withDensity ρ).map e = μ.withDensity (fun x ↦ ρ (e.symm x)) := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply he.measurable hs, withDensity_apply _ (he.measurable hs),
    withDensity_apply _ hs]
  have h := setLIntegral_map hs (hρ.comp e.symm.measurable) he.measurable (μ := μ)
  rw [he.map_eq] at h; simpa [e.left_inv] using h.symm

private def shiftProdEquiv (θ : ℝ × ℝ) : ℝ × ℝ ≃ᵐ ℝ × ℝ where
  toFun z := (θ.1 + z.1, θ.2 + z.2); invFun p := (p.1 - θ.1, p.2 - θ.2)
  left_inv z := by ext <;> ring
  right_inv p := by ext <;> ring
  measurable_toFun :=
    (measurable_const.add measurable_fst).prodMk (measurable_const.add measurable_snd)
  measurable_invFun := (measurable_fst.sub_const θ.1).prodMk (measurable_snd.sub_const θ.2)

/-- `bivariateLocationMeasure (bivariateExpZeroPDF σ₁ σ₂) θ` is the shifted product of two
independent exponential laws with rates `σ₁⁻¹` and `σ₂⁻¹`. -/
theorem bivariateLocationMeasure_bivariateExpZeroPDF_eq_map {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (θ : ℝ × ℝ) :
    bivariateLocationMeasure (bivariateExpZeroPDF σ₁ σ₂) θ =
      ((expMeasure σ₁⁻¹).prod (expMeasure σ₂⁻¹)).map (fun z ↦ (θ.1 + z.1, θ.2 + z.2)) := by
  have hprod : (expMeasure σ₁⁻¹).prod (expMeasure σ₂⁻¹) = (volume : Measure (ℝ × ℝ)).withDensity
      (fun z ↦ ENNReal.ofReal (bivariateExpZeroPDF σ₁ σ₂ z)) := by
    rw [TauCeti.Probability.expMeasure_eq_withDensity,
      TauCeti.Probability.expMeasure_eq_withDensity, Measure.volume_eq_prod,
      prod_withDensity (f := exponentialPDF σ₁⁻¹) (g := exponentialPDF σ₂⁻¹)
        (measurable_exponentialPDFReal _).ennreal_ofReal
        (measurable_exponentialPDFReal _).ennreal_ofReal]
    exact congrArg volume.withDensity (funext fun z ↦ by
      rw [bivariateExpZeroPDF_apply, exponentialPDF, exponentialPDF,
        ← ENNReal.ofReal_mul (exponentialPDFReal_nonneg (inv_pos.2 hσ₁) z.1)])
  have hmp : MeasurePreserving (shiftProdEquiv θ) (volume : Measure (ℝ × ℝ)) volume := by
    rw [Measure.volume_eq_prod]
    exact (measurePreserving_add_left volume θ.1).prod (measurePreserving_add_left volume θ.2)
  rw [hprod, bivariateLocationMeasure_def]
  exact (map_withDensity_of_measurePreserving hmp
    (isBivariateDensity_bivariateExpZeroPDF hσ₁ hσ₂).measurable.ennreal_ofReal).symm

private lemma quantile_expMeasure_half_rate {r : ℝ} (hr : 0 < r) :
    (expMeasure r).quantile (1 / 2) = r⁻¹ * Real.log 2 := by
  rw [TauCeti.Probability.quantile_expMeasure hr (by norm_num),
    show -Real.log (1 - 1 / 2 : ℝ) = Real.log 2 by
      rw [show (1 - 1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv, neg_neg],
    div_eq_mul_inv, mul_comm]

/-- Median of the exponential law with scale `σ` (rate `σ⁻¹`) is `σ * log 2`. -/
theorem quantile_expMeasure_half {σ : ℝ} (hσ : 0 < σ) :
    (expMeasure σ⁻¹).quantile (1 / 2) = σ * Real.log 2 := by
  simpa only [inv_inv] using quantile_expMeasure_half_rate (inv_pos.2 hσ)

private lemma hasStrictMedianNeighborhood_withDensity_exponential_add {r a : ℝ} (hr : 0 < r) :
    HasStrictMedianNeighborhood
      (volume.withDensity fun s ↦ ENNReal.ofReal (exponentialPDFReal r (s - a)))
      (a + Real.log 2 / r) := by
  have hpos : 0 < Real.log 2 / r := div_pos (Real.log_pos (by norm_num)) hr
  exact hasStrictMedianNeighborhood_withDensity_of_pos_Ioo
    (a := a) (b := a + Real.log 2 / r + 1)
    ((measurable_exponentialPDFReal r).comp (measurable_sub_const a))
    ⟨by linarith, by linarith⟩ fun s hs ↦ exponentialPDFReal_pos hr (sub_pos.2 hs.1)

/-- The exponential law with scale `σ` satisfies `HasStrictMedianNeighborhood` at its median. -/
theorem hasStrictMedianNeighborhood_expMeasure_half {σ : ℝ} (hσ : 0 < σ) :
    HasStrictMedianNeighborhood (expMeasure σ⁻¹) (σ * Real.log 2) := by
  have heq : expMeasure σ⁻¹ =
      volume.withDensity fun s ↦ ENNReal.ofReal (exponentialPDFReal σ⁻¹ (s - 0)) := by
    rw [TauCeti.Probability.expMeasure_eq_withDensity]
    exact congrArg volume.withDensity (funext fun s ↦ by simp [exponentialPDF])
  rw [heq, show σ * Real.log 2 = 0 + Real.log 2 / σ⁻¹ by rw [zero_add, div_inv_eq_mul, mul_comm]]
  exact hasStrictMedianNeighborhood_withDensity_exponential_add (inv_pos.2 hσ)

private def expDiffNorm (σ₁ σ₂ lam t : ℝ) : ℝ :=
  (σ₁ + σ₂)⁻¹ * Real.exp (-(max (-t + lam) 0 / σ₁ + max (t - lam) 0 / σ₂))

private lemma bivariateExpZeroPDF_slice1_eq {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (lam t s : ℝ) :
    bivariateExpZeroPDF σ₁ σ₂ (s, s + t - lam) =
      expDiffNorm σ₁ σ₂ lam t * exponentialPDFReal (expRateSum σ₁ σ₂) (s - max (-t + lam) 0) := by
  rw [bivariateExpZeroPDF_apply, exponentialPDFReal_eq_ite, exponentialPDFReal_eq_ite,
    exponentialPDFReal_eq_ite]
  by_cases hs : 0 ≤ s - max (-t + lam) 0
  · have hs1 : 0 ≤ s := (le_max_right (-t + lam) 0).trans (sub_nonneg.1 hs)
    have hs2 : 0 ≤ s + t - lam := by
      have h1 : -t + lam ≤ s := (le_max_left (-t + lam) 0).trans (sub_nonneg.1 hs); linarith
    simp only [hs1, hs2, hs, ↓reduceIte]; unfold expDiffNorm
    have hpref : σ₁⁻¹ * σ₂⁻¹ = (σ₁ + σ₂)⁻¹ * expRateSum σ₁ σ₂ := by
      rw [expRateSum_def]; field_simp; ring
    have hexp : -(σ₁⁻¹ * s) + -(σ₂⁻¹ * (s + t - lam)) =
        -(max (-t + lam) 0 / σ₁ + max (t - lam) 0 / σ₂) +
          -(expRateSum σ₁ σ₂ * (s - max (-t + lam) 0)) := by
      rw [expRateSum_def]
      rcases le_total (-t + lam) 0 with htl | htl
      · rw [max_eq_right htl, max_eq_left (by linarith)]; ring
      · rw [max_eq_left htl, max_eq_right (by linarith)]; ring
    rw [mul_mul_mul_comm, ← Real.exp_add, hexp, Real.exp_add, hpref]; ring
  · have hnot : ¬ (0 ≤ s ∧ 0 ≤ s + t - lam) := fun ⟨hs1, hs2⟩ ↦ hs (by
      rw [sub_nonneg, max_le_iff]; exact ⟨by linarith, hs1⟩)
    simp only [hs, ↓reduceIte, mul_zero]
    rcases not_and_or.1 hnot with h | h <;> simp only [h, ↓reduceIte, zero_mul, mul_zero]

private lemma bivariateExpZeroPDF_slice2_eq {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (lam t s : ℝ) :
    bivariateExpZeroPDF σ₁ σ₂ (s - t + lam, s) =
      expDiffNorm σ₁ σ₂ lam t * exponentialPDFReal (expRateSum σ₁ σ₂) (s - max (t - lam) 0) := by
  have h1 := bivariateExpZeroPDF_slice1_eq hσ₂ hσ₁ t lam s
  have hnorm : expDiffNorm σ₂ σ₁ t lam = expDiffNorm σ₁ σ₂ lam t := by
    unfold expDiffNorm
    rw [show -lam + t = t - lam by ring, show lam - t = -t + lam by ring, add_comm σ₂ σ₁,
      add_comm (max (t - lam) 0 / σ₂)]
  rw [hnorm, show expRateSum σ₂ σ₁ = expRateSum σ₁ σ₂ from add_comm _ _,
    show -lam + t = t - lam by ring] at h1
  rw [← h1, bivariateExpZeroPDF_apply, bivariateExpZeroPDF_apply, mul_comm,
    show s + lam - t = s - t + lam by ring]

/-- Explicit marginal p.d.f. of `D = X₂ - X₁` for independent shifted exponentials. -/
theorem locDiffPDF_bivariateExpZeroPDF_eq {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (lam t : ℝ) :
    locDiffPDF (bivariateExpZeroPDF σ₁ σ₂) lam t =
      (σ₁ + σ₂)⁻¹ * Real.exp (-(max (-t + lam) 0 / σ₁ + max (t - lam) 0 / σ₂)) := by
  rw [locDiffPDF_def]; simp_rw [bivariateExpZeroPDF_slice1_eq hσ₁ hσ₂ lam t]
  rw [integral_const_mul, integral_sub_right_eq_self (exponentialPDFReal (expRateSum σ₁ σ₂)),
    integral_exponentialPDFReal_eq_one (expRateSum_pos hσ₁ hσ₂), mul_one]; rfl

/-- `locDiffPDF` of `bivariateExpZeroPDF` is strictly positive everywhere on `ℝ`. -/
theorem locDiffPDF_bivariateExpZeroPDF_pos {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (lam t : ℝ) : 0 < locDiffPDF (bivariateExpZeroPDF σ₁ σ₂) lam t := by
  rw [locDiffPDF_bivariateExpZeroPDF_eq hσ₁ hσ₂]; positivity

/-- Conditional p.d.f. of `Z₁` given `D = t` is a shifted exponential p.d.f. -/
theorem locCondPDF1_bivariateExpZeroPDF_eq {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (lam t s : ℝ) :
    locCondPDF1 (bivariateExpZeroPDF σ₁ σ₂) lam t s =
      exponentialPDFReal (expRateSum σ₁ σ₂) (s - max (-t + lam) 0) := by
  rw [locCondPDF1_def, bivariateExpZeroPDF_slice1_eq hσ₁ hσ₂,
    locDiffPDF_bivariateExpZeroPDF_eq hσ₁ hσ₂]
  exact mul_div_cancel_left₀ _ (by unfold expDiffNorm; positivity)

/-- Conditional p.d.f. of `Z₂` given `D = t` is a shifted exponential p.d.f. -/
theorem locCondPDF2_bivariateExpZeroPDF_eq {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (lam t s : ℝ) :
    locCondPDF2 (bivariateExpZeroPDF σ₁ σ₂) lam t s =
      exponentialPDFReal (expRateSum σ₁ σ₂) (s - max (t - lam) 0) := by
  rw [locCondPDF2_def, bivariateExpZeroPDF_slice2_eq hσ₁ hσ₂,
    locDiffPDF_bivariateExpZeroPDF_eq hσ₁ hσ₂]
  exact mul_div_cancel_left₀ _ (by unfold expDiffNorm; positivity)

private lemma map_add_expMeasure_eq_withDensity (r a : ℝ) :
    (expMeasure r).map (· + a) =
      volume.withDensity fun s ↦ ENNReal.ofReal (exponentialPDFReal r (s - a)) := by
  rw [TauCeti.Probability.expMeasure_eq_withDensity]
  exact map_withDensity_of_measurePreserving (e := ⟨⟨(· + a), (· - a),
    fun _ ↦ by ring, fun _ ↦ by ring⟩, measurable_add_const a, measurable_sub_const a⟩)
    (measurePreserving_add_right volume a) (measurable_exponentialPDFReal r).ennreal_ofReal

/-- Conditional law of `Z₁` given `D = t` is a shifted exponential law of rate `σ₁⁻¹ + σ₂⁻¹`. -/
theorem locCondMeasure1_bivariateExpZeroPDF_eq {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (lam t : ℝ) :
    locCondMeasure1 (bivariateExpZeroPDF σ₁ σ₂) lam t =
      (expMeasure (expRateSum σ₁ σ₂)).map (· + max (-t + lam) 0) := by
  rw [locCondMeasure1_def, map_add_expMeasure_eq_withDensity]
  exact congrArg volume.withDensity
    (funext fun s ↦ congrArg ENNReal.ofReal (locCondPDF1_bivariateExpZeroPDF_eq hσ₁ hσ₂ lam t s))

/-- Conditional law of `Z₂` given `D = t` is a shifted exponential law of rate `σ₁⁻¹ + σ₂⁻¹`. -/
theorem locCondMeasure2_bivariateExpZeroPDF_eq {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (lam t : ℝ) :
    locCondMeasure2 (bivariateExpZeroPDF σ₁ σ₂) lam t =
      (expMeasure (expRateSum σ₁ σ₂)).map (· + max (t - lam) 0) := by
  rw [locCondMeasure2_def, map_add_expMeasure_eq_withDensity]
  exact congrArg volume.withDensity
    (funext fun s ↦ congrArg ENNReal.ofReal (locCondPDF2_bivariateExpZeroPDF_eq hσ₁ hσ₂ lam t s))

private lemma quantile_map_add_expRateSum {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (a : ℝ) :
    ((expMeasure (expRateSum σ₁ σ₂)).map (· + a)).quantile (1 / 2) =
      a + σHarm σ₁ σ₂ * Real.log 2 := by
  have hr := expRateSum_pos hσ₁ hσ₂
  have _ := isProbabilityMeasure_expMeasure hr
  rw [Measure.quantile_map_of_monotone (g := (· + a)) (fun _ _ h ↦ add_le_add_left h a)
      (continuous_add_const a) (by norm_num) (by norm_num),
    quantile_expMeasure_half_rate hr, expRateSum_inv hσ₁ hσ₂, add_comm]

/-- Conditional median `m_λ^{(1)}(t)` of `Z₁` given `D = t`. -/
theorem locCondMedian1_bivariateExpZeroPDF_eq {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (lam t : ℝ) :
    locCondMedian1 (bivariateExpZeroPDF σ₁ σ₂) lam t =
      max (-t + lam) 0 + σHarm σ₁ σ₂ * Real.log 2 := by
  rw [locCondMedian1_def, locCondMeasure1_bivariateExpZeroPDF_eq hσ₁ hσ₂,
    quantile_map_add_expRateSum hσ₁ hσ₂]

/-- Conditional median `m_λ^{(2)}(t)` of `Z₂` given `D = t`. -/
theorem locCondMedian2_bivariateExpZeroPDF_eq {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (lam t : ℝ) :
    locCondMedian2 (bivariateExpZeroPDF σ₁ σ₂) lam t =
      max 0 (t - lam) + σHarm σ₁ σ₂ * Real.log 2 := by
  rw [locCondMedian2_def, locCondMeasure2_bivariateExpZeroPDF_eq hσ₁ hσ₂,
    quantile_map_add_expRateSum hσ₁ hσ₂, max_comm]

/-- For fixed `t`, `locCondMedian1` is monotone in `λ`. -/
theorem monotone_locCondMedian1_bivariateExpZeroPDF {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (t : ℝ) : Monotone (fun lam ↦ locCondMedian1 (bivariateExpZeroPDF σ₁ σ₂) lam t) := by
  intro _ _ hlam; dsimp only
  rw [locCondMedian1_bivariateExpZeroPDF_eq hσ₁ hσ₂, locCondMedian1_bivariateExpZeroPDF_eq hσ₁ hσ₂]
  gcongr

/-- For fixed `t`, `locCondMedian2` is antitone in `λ`. -/
theorem antitone_locCondMedian2_bivariateExpZeroPDF {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (t : ℝ) : Antitone (fun lam ↦ locCondMedian2 (bivariateExpZeroPDF σ₁ σ₂) lam t) := by
  intro _ _ hlam; dsimp only
  rw [locCondMedian2_bivariateExpZeroPDF_eq hσ₁ hσ₂, locCondMedian2_bivariateExpZeroPDF_eq hσ₁ hσ₂]
  gcongr

/-- `locCondMeasure1` satisfies `HasStrictMedianNeighborhood` at `locCondMedian1`. -/
theorem hasStrictMedianNeighborhood_locCondMeasure1_bivariateExpZeroPDF {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (lam t : ℝ) :
    HasStrictMedianNeighborhood (locCondMeasure1 (bivariateExpZeroPDF σ₁ σ₂) lam t)
      (locCondMedian1 (bivariateExpZeroPDF σ₁ σ₂) lam t) := by
  rw [locCondMeasure1_bivariateExpZeroPDF_eq hσ₁ hσ₂, map_add_expMeasure_eq_withDensity,
    locCondMedian1_bivariateExpZeroPDF_eq hσ₁ hσ₂, ← expRateSum_inv hσ₁ hσ₂, mul_comm,
    ← div_eq_mul_inv]
  exact hasStrictMedianNeighborhood_withDensity_exponential_add (expRateSum_pos hσ₁ hσ₂)

/-- `locCondMeasure2` satisfies `HasStrictMedianNeighborhood` at `locCondMedian2`. -/
theorem hasStrictMedianNeighborhood_locCondMeasure2_bivariateExpZeroPDF {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (lam t : ℝ) :
    HasStrictMedianNeighborhood (locCondMeasure2 (bivariateExpZeroPDF σ₁ σ₂) lam t)
      (locCondMedian2 (bivariateExpZeroPDF σ₁ σ₂) lam t) := by
  rw [locCondMeasure2_bivariateExpZeroPDF_eq hσ₁ hσ₂, map_add_expMeasure_eq_withDensity,
    locCondMedian2_bivariateExpZeroPDF_eq hσ₁ hσ₂, max_comm, ← expRateSum_inv hσ₁ hσ₂, mul_comm,
    ← div_eq_mul_inv]
  exact hasStrictMedianNeighborhood_withDensity_exponential_add (expRateSum_pos hσ₁ hσ₂)

/-- Any measurable set `S ⊆ ℝ` of positive Lebesgue measure receives strictly positive
probability under `D = X₂ - X₁`. -/
theorem bivariateLocation_bivariateExpZeroPDF_diff_pos_of_volume_pos {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (θ : ℝ × ℝ) {S : Set ℝ}
    (hSm : MeasurableSet S) (hS : 0 < volume S) :
    0 < (bivariateLocationMeasure (bivariateExpZeroPDF σ₁ σ₂) θ).real {p | p.2 - p.1 ∈ S} := by
  have hd := isBivariateDensity_bivariateExpZeroPDF hσ₁ hσ₂
  rw [bivariateLocation_diff_measureReal_eq hd θ hSm]
  refine (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun t ↦
    (locDiffPDF_bivariateExpZeroPDF_pos hσ₁ hσ₂ (θ.2 - θ.1) t).le)
    (integrable_locDiffPDF hd (θ.2 - θ.1)).integrableOn).2 ?_
  have hsupp : Function.support (locDiffPDF (bivariateExpZeroPDF σ₁ σ₂) (θ.2 - θ.1)) = univ :=
    Function.support_eq_univ fun t ↦ (locDiffPDF_bivariateExpZeroPDF_pos hσ₁ hσ₂ _ t).ne'
  rwa [hsupp, univ_inter]

/-- Any nondegenerate open interval `(a, b)` receives strictly positive probability under `D`. -/
theorem bivariateLocation_bivariateExpZeroPDF_diff_Ioo_pos {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (θ : ℝ × ℝ) {a b : ℝ} (hab : a < b) :
    0 < (bivariateLocationMeasure (bivariateExpZeroPDF σ₁ σ₂) θ).real {p | p.2 - p.1 ∈ Ioo a b} :=
  bivariateLocation_bivariateExpZeroPDF_diff_pos_of_volume_pos hσ₁ hσ₂ θ measurableSet_Ioo
    (by simp [hab])

/-- Every left closed ray `(-∞, a]` receives strictly positive probability under `D`. -/
theorem bivariateLocation_bivariateExpZeroPDF_diff_Iic_pos {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (θ : ℝ × ℝ) (a : ℝ) :
    0 < (bivariateLocationMeasure (bivariateExpZeroPDF σ₁ σ₂) θ).real {p | p.2 - p.1 ∈ Iic a} :=
  bivariateLocation_bivariateExpZeroPDF_diff_pos_of_volume_pos hσ₁ hσ₂ θ measurableSet_Iic (by simp)

/-- Every right closed ray `[a, ∞)` receives strictly positive probability under `D`. -/
theorem bivariateLocation_bivariateExpZeroPDF_diff_Ici_pos {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (θ : ℝ × ℝ) (a : ℝ) :
    0 < (bivariateLocationMeasure (bivariateExpZeroPDF σ₁ σ₂) θ).real {p | p.2 - p.1 ∈ Ici a} :=
  bivariateLocation_bivariateExpZeroPDF_diff_pos_of_volume_pos hσ₁ hσ₂ θ measurableSet_Ici (by simp)

private lemma bivariateLocation_diff_Ici_lt_one {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (θ : ℝ × ℝ) (c : ℝ) :
    (bivariateLocationMeasure (bivariateExpZeroPDF σ₁ σ₂) θ).real {p | c ≤ p.2 - p.1} < 1 := by
  have hd := isBivariateDensity_bivariateExpZeroPDF hσ₁ hσ₂
  have _ := isProbabilityMeasure_bivariateLocationMeasure hd θ
  have hAp : MeasurableSet {p : ℝ × ℝ | c ≤ p.2 - p.1} :=
    measurableSet_Ici.preimage (measurable_snd.sub measurable_fst)
  have hcompl := probReal_compl_eq_one_sub
    (μ := bivariateLocationMeasure (bivariateExpZeroPDF σ₁ σ₂) θ) hAp
  have hpos := bivariateLocation_bivariateExpZeroPDF_diff_pos_of_volume_pos hσ₁ hσ₂ θ
    (S := Iio c) measurableSet_Iio (by simp)
  have heq : {p : ℝ × ℝ | p.2 - p.1 ∈ Iio c} = {p : ℝ × ℝ | c ≤ p.2 - p.1}ᶜ := by
    ext p; simp
  linarith [heq ▸ hpos]

private lemma exp_locCondMedian1_lower {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    ∀ lam ≥ 0, ∀ t, 0 < locDiffPDF (bivariateExpZeroPDF σ₁ σ₂) lam t →
      max 0 (-t) + σHarm σ₁ σ₂ * Real.log 2 ≤ locCondMedian1 (bivariateExpZeroPDF σ₁ σ₂) lam t := by
  intro lam hlam t _
  rw [locCondMedian1_bivariateExpZeroPDF_eq hσ₁ hσ₂, max_comm 0 (-t)]; gcongr; linarith

private lemma exp_locCondMedian2_bounds {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    ∀ lam ≥ 0, ∀ t, 0 < locDiffPDF (bivariateExpZeroPDF σ₁ σ₂) lam t →
      σHarm σ₁ σ₂ * Real.log 2 ≤ locCondMedian2 (bivariateExpZeroPDF σ₁ σ₂) lam t ∧
        locCondMedian2 (bivariateExpZeroPDF σ₁ σ₂) lam t ≤ max t 0 + σHarm σ₁ σ₂ * Real.log 2 := by
  intro lam hlam t _
  rw [locCondMedian2_bivariateExpZeroPDF_eq hσ₁ hσ₂]
  refine ⟨le_add_of_nonneg_left (le_max_left 0 (t - lam)), ?_⟩
  rw [max_comm t 0]; gcongr; linarith

end ExponentialDensityAndQuantiles

section Example3_1_2

/-- Unrestricted Pitman-nearest location equivariant estimator (`PNLEE`) for `θ₁`. -/
def expEst1PNLEE (σ₁ : ℝ) (p : ℝ × ℝ) : ℝ := p.1 - σ₁ * Real.log 2
/-- Function-level unfolding lemma for `expEst1PNLEE`. -/
theorem expEst1PNLEE_def (σ₁ : ℝ) : expEst1PNLEE σ₁ = fun p ↦ p.1 - σ₁ * Real.log 2 := by rfl
/-- Pointwise unfolding lemma for `expEst1PNLEE`. -/
@[simp] theorem expEst1PNLEE_apply (σ₁ : ℝ) (p : ℝ × ℝ) :
    expEst1PNLEE σ₁ p = p.1 - σ₁ * Real.log 2 := by rfl

/-- Restricted MLE `min X₁ X₂` for `θ₁` under `θ₁ ≤ θ₂`. -/
def expEst1RMLE (p : ℝ × ℝ) : ℝ := min p.1 p.2
/-- Function-level unfolding lemma for `expEst1RMLE`. -/
theorem expEst1RMLE_def : expEst1RMLE = fun p ↦ min p.1 p.2 := by rfl
/-- Pointwise unfolding lemma for `expEst1RMLE`. -/
@[simp] theorem expEst1RMLE_apply (p : ℝ × ℝ) : expEst1RMLE p = min p.1 p.2 := by rfl

/-- Improved shrinkage estimator `δ_{1,PNLEE}^*` dominating `expEst1PNLEE` under `θ₁ ≤ θ₂`. -/
def expEst1PNLEEStar (σ₁ σ₂ : ℝ) (p : ℝ × ℝ) : ℝ :=
  min (p.2 - σHarm σ₁ σ₂ * Real.log 2) (p.1 - σ₁ * Real.log 2)
/-- Function-level unfolding lemma for `expEst1PNLEEStar`. -/
theorem expEst1PNLEEStar_def (σ₁ σ₂ : ℝ) :
    expEst1PNLEEStar σ₁ σ₂ =
      fun p ↦ min (p.2 - σHarm σ₁ σ₂ * Real.log 2) (p.1 - σ₁ * Real.log 2) := by rfl
/-- Pointwise unfolding lemma for `expEst1PNLEEStar`. -/
@[simp] theorem expEst1PNLEEStar_apply (σ₁ σ₂ : ℝ) (p : ℝ × ℝ) :
    expEst1PNLEEStar σ₁ σ₂ p =
      min (p.2 - σHarm σ₁ σ₂ * Real.log 2) (p.1 - σ₁ * Real.log 2) := by rfl

/-- Improved shrinkage estimator `δ_{1,RMLE}^*` dominating `expEst1RMLE` under `θ₁ ≤ θ₂`. -/
def expEst1RMLEStar (σ₁ σ₂ : ℝ) (p : ℝ × ℝ) : ℝ := min p.1 p.2 - σHarm σ₁ σ₂ * Real.log 2
/-- Function-level unfolding lemma for `expEst1RMLEStar`. -/
theorem expEst1RMLEStar_def (σ₁ σ₂ : ℝ) :
    expEst1RMLEStar σ₁ σ₂ = fun p ↦ min p.1 p.2 - σHarm σ₁ σ₂ * Real.log 2 := by rfl
/-- Pointwise unfolding lemma for `expEst1RMLEStar`. -/
@[simp] theorem expEst1RMLEStar_apply (σ₁ σ₂ : ℝ) (p : ℝ × ℝ) :
    expEst1RMLEStar σ₁ σ₂ p = min p.1 p.2 - σHarm σ₁ σ₂ * Real.log 2 := by rfl

/-- Equivariant form of `expEst1RMLE`: `X₁ - max 0 (-D)`. -/
theorem expEst1RMLE_eq_sub_max (p : ℝ × ℝ) : expEst1RMLE p = p.1 - max 0 (-(p.2 - p.1)) := by
  rw [expEst1RMLE_apply]
  rcases le_total p.1 p.2 with h | h
  · rw [min_eq_left h, max_eq_left (by linarith), sub_zero]
  · rw [min_eq_right h, max_eq_right (by linarith)]; ring

/-- Equivariant shrinkage form of `expEst1PNLEEStar`:
`X₁ - max (max 0 (-D) + σHarm σ₁ σ₂ * log 2) (σ₁ * log 2)`. -/
theorem expEst1PNLEEStar_eq_sub_max {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (p : ℝ × ℝ) :
    expEst1PNLEEStar σ₁ σ₂ p =
      p.1 - max (max 0 (-(p.2 - p.1)) + σHarm σ₁ σ₂ * Real.log 2) (σ₁ * Real.log 2) := by
  rw [expEst1PNLEEStar_apply]
  have hlt : σHarm σ₁ σ₂ * Real.log 2 ≤ σ₁ * Real.log 2 :=
    mul_le_mul_of_nonneg_right (σHarm_lt_fst hσ₁ hσ₂).le (Real.log_nonneg (by norm_num))
  rcases le_total p.1 p.2 with h | h
  · rw [max_eq_left (by linarith : -(p.2 - p.1) ≤ 0), zero_add, max_eq_right hlt,
      min_eq_right (by linarith)]
  · rw [max_eq_right (by linarith : 0 ≤ -(p.2 - p.1))]
    rcases le_total (-(p.2 - p.1) + σHarm σ₁ σ₂ * Real.log 2) (σ₁ * Real.log 2) with h2 | h2
    · rw [max_eq_right h2, min_eq_right (by linarith)]
    · rw [max_eq_left h2, min_eq_left (by linarith)]; ring

/-- Equivariant shrinkage form of `expEst1RMLEStar`:
`X₁ - (max 0 (-D) + σHarm σ₁ σ₂ * log 2)`. -/
theorem expEst1RMLEStar_eq_sub_max (σ₁ σ₂ : ℝ) (p : ℝ × ℝ) :
    expEst1RMLEStar σ₁ σ₂ p = p.1 - (max 0 (-(p.2 - p.1)) + σHarm σ₁ σ₂ * Real.log 2) := by
  rw [expEst1RMLEStar_apply, ← expEst1RMLE_apply, expEst1RMLE_eq_sub_max]; ring

/-- Unrestricted `PNLEE` optimality of `expEst1PNLEE σ₁` for `θ₁` in the exponential model. -/
theorem expEst1PNLEE_isGenPitmanNearest {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {W : ℝ → ℝ} (hW : IsGeneralLocationLoss W) (hWc : ContinuousAt W 0) :
    IsGenPitmanNearest (bivariateLocationMeasure (bivariateExpZeroPDF σ₁ σ₂))
      (fun θ a ↦ W (a - θ.1)) Set.univ {fun p : ℝ × ℝ ↦ p.1 - c | c : ℝ} (expEst1PNLEE σ₁) := by
  have hd := isBivariateDensity_bivariateExpZeroPDF hσ₁ hσ₂
  have _ := fun θ ↦ isProbabilityMeasure_bivariateLocationMeasure hd θ
  have _ := isProbabilityMeasure_expMeasure (inv_pos.2 hσ₁)
  have _ := isProbabilityMeasure_expMeasure (inv_pos.2 hσ₂)
  have hlaw : ∀ θ : ℝ × ℝ, HasLaw (fun p : ℝ × ℝ ↦ p.1 - θ.1) (expMeasure σ₁⁻¹)
      (bivariateLocationMeasure (bivariateExpZeroPDF σ₁ σ₂) θ) := fun θ ↦
    ⟨(measurable_fst.sub_const θ.1).aemeasurable, by
      rw [bivariateLocationMeasure_bivariateExpZeroPDF_eq_map hσ₁ hσ₂ θ,
        Measure.map_map (by fun_prop) (by fun_prop),
        show (fun p : ℝ × ℝ ↦ p.1 - θ.1) ∘ (fun z : ℝ × ℝ ↦ (θ.1 + z.1, θ.2 + z.2)) =
          Prod.fst from funext fun _ ↦ by simp,
        Measure.map_fst_prod, measure_univ, one_smul]⟩
  simpa only [expEst1PNLEE_def, quantile_expMeasure_half hσ₁] using
    pnlee_isGenPitmanNearest_const (τ := Prod.fst) (X := Prod.fst) hlaw
      (by rw [quantile_expMeasure_half hσ₁]; exact hasStrictMedianNeighborhood_expMeasure_half hσ₁)
      hW hWc Set.univ

/-- **Example 3.1.2 (iii)** (repaired cutoff `<` vs `≥`): any measurable intermediate shift `ψ₁₀`
between `σ₁ * log 2` and `l^{(1)}(t)` below `-(σ₁ ^ 2 / (σ₁ + σ₂)) * log 2` (and equal to
`σ₁ * log 2` at and above the cutoff) yields an estimator `GPN`-nearer to `θ₁` than
`expEst1PNLEE σ₁`. -/
theorem expEst1_intermediate_nearer_pnlee {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {W : ℝ → ℝ} (hW : IsGeneralLocationLoss W) (hWc : ContinuousAt W 0)
    {ψ₁₀ : ℝ → ℝ} (hψ₁₀ : Measurable ψ₁₀)
    (hlt : ∀ t < -(σ₁ ^ 2 / (σ₁ + σ₂)) * Real.log 2,
      σ₁ * Real.log 2 < ψ₁₀ t ∧ ψ₁₀ t ≤ -t + σHarm σ₁ σ₂ * Real.log 2)
    (hge : ∀ t ≥ -(σ₁ ^ 2 / (σ₁ + σ₂)) * Real.log 2, ψ₁₀ t = σ₁ * Real.log 2) :
    IsGenPitmanNearerEverywhere (bivariateLocationMeasure (bivariateExpZeroPDF σ₁ σ₂))
      (fun θ a ↦ W (a - θ.1)) orderedLocationSet
      (fun p ↦ p.1 - ψ₁₀ (p.2 - p.1)) (expEst1PNLEE σ₁) := by
  have hd := isBivariateDensity_bivariateExpZeroPDF hσ₁ hσ₂
  let l : ℝ → ℝ := fun t ↦ max 0 (-t) + σHarm σ₁ σ₂ * Real.log 2
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos_cut : 0 ≤ σ₁ ^ 2 / (σ₁ + σ₂) * Real.log 2 := by positivity
  have hcut : ∀ t, σ₁ * Real.log 2 < l t ↔ t < -(σ₁ ^ 2 / (σ₁ + σ₂)) * Real.log 2 := fun t ↦ by
    have hsub := sub_σHarm_fst hσ₁ hσ₂; dsimp [l]
    rcases le_or_gt t 0 with ht | ht
    · rw [max_eq_right (neg_nonneg.2 ht)]; constructor <;> intro h <;> nlinarith
    · rw [max_eq_left (neg_nonpos.2 ht.le), zero_add]
      exact iff_of_false (not_lt.2 (mul_le_mul_of_nonneg_right (σHarm_lt_fst hσ₁ hσ₂).le
        hlog_pos.le)) (not_lt.2 (by linarith))
  refine location_first_cor_lower hd hW hWc
    (fun lam _ t _ ↦ hasStrictMedianNeighborhood_locCondMeasure1_bivariateExpZeroPDF hσ₁ hσ₂ lam t)
    measurable_const hψ₁₀ (exp_locCondMedian1_lower hσ₁ hσ₂) ?_ ?_ ?_
  · intro t ht; have ht' := (hcut t).1 ht
    rw [max_eq_right (neg_nonneg.2 (by linarith : t ≤ 0))]; exact hlt t ht'
  · exact fun t ht ↦ hge t (not_lt.1 ((hcut t).not.1 (not_lt.2 ht)))
  · intro θ _
    rw [show {p : ℝ × ℝ | l (p.2 - p.1) ≤ σ₁ * Real.log 2} =
        {p : ℝ × ℝ | -(σ₁ ^ 2 / (σ₁ + σ₂)) * Real.log 2 ≤ p.2 - p.1} from by
      ext p; simp only [mem_ofPred_eq, ← not_lt, hcut]]
    exact bivariateLocation_diff_Ici_lt_one hσ₁ hσ₂ θ _

/-- **Example 3.1.2 (i)**: `expEst1PNLEEStar` is uniformly strictly generalized Pitman nearer to
`θ₁` than `expEst1PNLEE` on `orderedLocationSet`. -/
theorem expEst1PNLEEStar_nearer_pnlee {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {W : ℝ → ℝ} (hW : IsGeneralLocationLoss W) (hWc : ContinuousAt W 0) :
    IsGenPitmanNearerEverywhere (bivariateLocationMeasure (bivariateExpZeroPDF σ₁ σ₂))
      (fun θ a ↦ W (a - θ.1)) orderedLocationSet (expEst1PNLEEStar σ₁ σ₂) (expEst1PNLEE σ₁) := by
  let ψ₁₀ : ℝ → ℝ := fun t ↦ max (max 0 (-t) + σHarm σ₁ σ₂ * Real.log 2) (σ₁ * Real.log 2)
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos_cut : 0 ≤ σ₁ ^ 2 / (σ₁ + σ₂) * Real.log 2 := by positivity
  have hsub := sub_σHarm_fst hσ₁ hσ₂
  have hdom := expEst1_intermediate_nearer_pnlee hσ₁ hσ₂ hW hWc
    (((measurable_const.max measurable_neg).add_const _).max measurable_const : Measurable ψ₁₀)
    (fun t ht ↦ by
      have hgt : σ₁ * Real.log 2 < -t + σHarm σ₁ σ₂ * Real.log 2 := by nlinarith
      rw [max_eq_right (by linarith : 0 ≤ -t), max_eq_left hgt.le]; exact ⟨hgt, le_rfl⟩)
    (fun t ht ↦ by
      rcases le_or_gt t 0 with ht0 | ht0
      · rw [max_eq_right (neg_nonneg.2 ht0), max_eq_right (by nlinarith)]
      · rw [max_eq_left (neg_nonpos.2 ht0.le), zero_add,
          max_eq_right (mul_le_mul_of_nonneg_right (σHarm_lt_fst hσ₁ hσ₂).le hlog_pos.le)])
  rwa [show (fun p : ℝ × ℝ ↦ p.1 - ψ₁₀ (p.2 - p.1)) = expEst1PNLEEStar σ₁ σ₂ from
    funext fun p ↦ (expEst1PNLEEStar_eq_sub_max hσ₁ hσ₂ p).symm] at hdom

/-- **Example 3.1.2 (iv)** (repaired strict lower bound): any measurable `ψ₁₀` satisfying
`-t < ψ₁₀ t ≤ -t + σHarm σ₁ σ₂ * log 2` for `t ≤ 0` and `0 < ψ₁₀ t ≤ σHarm σ₁ σ₂ * log 2` for
`0 < t` yields an estimator `GPN`-nearer to `θ₁` than `expEst1RMLE`. -/
theorem expEst1_intermediate_nearer_rmle {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {W : ℝ → ℝ} (hW : IsGeneralLocationLoss W) (hWc : ContinuousAt W 0)
    {ψ₁₀ : ℝ → ℝ} (hψ₁₀ : Measurable ψ₁₀)
    (hle : ∀ t ≤ 0, -t < ψ₁₀ t ∧ ψ₁₀ t ≤ -t + σHarm σ₁ σ₂ * Real.log 2)
    (hgt : ∀ t > 0, 0 < ψ₁₀ t ∧ ψ₁₀ t ≤ σHarm σ₁ σ₂ * Real.log 2) :
    IsGenPitmanNearerEverywhere (bivariateLocationMeasure (bivariateExpZeroPDF σ₁ σ₂))
      (fun θ a ↦ W (a - θ.1)) orderedLocationSet (fun p ↦ p.1 - ψ₁₀ (p.2 - p.1)) expEst1RMLE := by
  have hd := isBivariateDensity_bivariateExpZeroPDF hσ₁ hσ₂
  let ψ : ℝ → ℝ := fun t ↦ max 0 (-t)
  let l : ℝ → ℝ := fun t ↦ max 0 (-t) + σHarm σ₁ σ₂ * Real.log 2
  have hc_pos : 0 < σHarm σ₁ σ₂ * Real.log 2 :=
    mul_pos (σHarm_pos hσ₁ hσ₂) (Real.log_pos (by norm_num))
  rw [← show (fun p : ℝ × ℝ ↦ p.1 - ψ (p.2 - p.1)) = expEst1RMLE from
    funext fun p ↦ (expEst1RMLE_eq_sub_max p).symm]
  refine location_first_cor_lower hd hW hWc
    (fun lam _ t _ ↦ hasStrictMedianNeighborhood_locCondMeasure1_bivariateExpZeroPDF hσ₁ hσ₂ lam t)
    (measurable_const.max measurable_neg) hψ₁₀ (exp_locCondMedian1_lower hσ₁ hσ₂) ?_ ?_ ?_
  · intro t _; rcases le_or_gt t 0 with ht | ht
    · simpa only [ψ, l, max_eq_right (neg_nonneg.2 ht)] using hle t ht
    · simpa only [ψ, l, max_eq_left (neg_nonpos.2 ht.le), zero_add] using hgt t ht
  · intro t ht; exfalso; dsimp [ψ, l] at ht; linarith
  · intro θ _
    rw [show {p : ℝ × ℝ | l (p.2 - p.1) ≤ ψ (p.2 - p.1)} = ∅ from by
      ext p; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      dsimp [ψ, l]; linarith]
    simp

/-- **Example 3.1.2 (ii)**: `expEst1RMLEStar` is uniformly strictly generalized Pitman nearer to
`θ₁` than `expEst1RMLE` on `orderedLocationSet`. -/
theorem expEst1RMLEStar_nearer_rmle {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {W : ℝ → ℝ} (hW : IsGeneralLocationLoss W) (hWc : ContinuousAt W 0) :
    IsGenPitmanNearerEverywhere (bivariateLocationMeasure (bivariateExpZeroPDF σ₁ σ₂))
      (fun θ a ↦ W (a - θ.1)) orderedLocationSet (expEst1RMLEStar σ₁ σ₂) expEst1RMLE := by
  let ψ₁₀ : ℝ → ℝ := fun t ↦ max 0 (-t) + σHarm σ₁ σ₂ * Real.log 2
  have hc_pos : 0 < σHarm σ₁ σ₂ * Real.log 2 :=
    mul_pos (σHarm_pos hσ₁ hσ₂) (Real.log_pos (by norm_num))
  have hdom := expEst1_intermediate_nearer_rmle hσ₁ hσ₂ hW hWc
    ((measurable_const.max measurable_neg).add_const _ : Measurable ψ₁₀)
    (fun t ht ↦ by rw [max_eq_right (neg_nonneg.2 ht)]; exact ⟨by linarith, le_rfl⟩)
    (fun t ht ↦ by rw [max_eq_left (neg_nonpos.2 ht.le), zero_add]; exact ⟨hc_pos, le_rfl⟩)
  rwa [show (fun p : ℝ × ℝ ↦ p.1 - ψ₁₀ (p.2 - p.1)) = expEst1RMLEStar σ₁ σ₂ from
    funext fun p ↦ (expEst1RMLEStar_eq_sub_max σ₁ σ₂ p).symm] at hdom

end Example3_1_2

section Example3_2_2

/-- Unrestricted Pitman-nearest location equivariant estimator (`PNLEE`) for `θ₂`. -/
def expEst2PNLEE (σ₂ : ℝ) (p : ℝ × ℝ) : ℝ := p.2 - σ₂ * Real.log 2
/-- Function-level unfolding lemma for `expEst2PNLEE`. -/
theorem expEst2PNLEE_def (σ₂ : ℝ) : expEst2PNLEE σ₂ = fun p ↦ p.2 - σ₂ * Real.log 2 := by rfl
/-- Pointwise unfolding lemma for `expEst2PNLEE`. -/
@[simp] theorem expEst2PNLEE_apply (σ₂ : ℝ) (p : ℝ × ℝ) :
    expEst2PNLEE σ₂ p = p.2 - σ₂ * Real.log 2 := by rfl

/-- Restricted MLE `X₂` for `θ₂` under `θ₁ ≤ θ₂`. -/
def expEst2RMLE (p : ℝ × ℝ) : ℝ := p.2
/-- Function-level unfolding lemma for `expEst2RMLE`. -/
theorem expEst2RMLE_def : expEst2RMLE = fun p ↦ p.2 := by rfl
/-- Pointwise unfolding lemma for `expEst2RMLE`. -/
@[simp] theorem expEst2RMLE_apply (p : ℝ × ℝ) : expEst2RMLE p = p.2 := by rfl

/-- Improved shrinkage estimator `δ_{2,RMLE}^*` dominating `expEst2RMLE` under `θ₁ ≤ θ₂`. -/
def expEst2RMLEStar (σ₁ σ₂ : ℝ) (p : ℝ × ℝ) : ℝ := p.2 - σHarm σ₁ σ₂ * Real.log 2
/-- Function-level unfolding lemma for `expEst2RMLEStar`. -/
theorem expEst2RMLEStar_def (σ₁ σ₂ : ℝ) :
    expEst2RMLEStar σ₁ σ₂ = fun p ↦ p.2 - σHarm σ₁ σ₂ * Real.log 2 := by rfl
/-- Pointwise unfolding lemma for `expEst2RMLEStar`. -/
@[simp] theorem expEst2RMLEStar_apply (σ₁ σ₂ : ℝ) (p : ℝ × ℝ) :
    expEst2RMLEStar σ₁ σ₂ p = p.2 - σHarm σ₁ σ₂ * Real.log 2 := by rfl

/-- Improved shrinkage estimator `δ_{2,PNLEE}^*` dominating `expEst2PNLEE` under `θ₁ ≤ θ₂`. -/
def expEst2PNLEEStar (σ₁ σ₂ : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.2 < p.1 then p.2 - σHarm σ₁ σ₂ * Real.log 2
  else if p.2 < p.1 + (σ₂ ^ 2 / (σ₁ + σ₂)) * Real.log 2 then p.1 - σHarm σ₁ σ₂ * Real.log 2
  else p.2 - σ₂ * Real.log 2
/-- Function-level unfolding lemma for `expEst2PNLEEStar`. -/
theorem expEst2PNLEEStar_def (σ₁ σ₂ : ℝ) :
    expEst2PNLEEStar σ₁ σ₂ = fun p ↦
      if p.2 < p.1 then p.2 - σHarm σ₁ σ₂ * Real.log 2
      else if p.2 < p.1 + (σ₂ ^ 2 / (σ₁ + σ₂)) * Real.log 2 then p.1 - σHarm σ₁ σ₂ * Real.log 2
      else p.2 - σ₂ * Real.log 2 := by rfl
/-- Pointwise unfolding lemma for `expEst2PNLEEStar`. -/
@[simp] theorem expEst2PNLEEStar_apply (σ₁ σ₂ : ℝ) (p : ℝ × ℝ) :
    expEst2PNLEEStar σ₁ σ₂ p =
      if p.2 < p.1 then p.2 - σHarm σ₁ σ₂ * Real.log 2
      else if p.2 < p.1 + (σ₂ ^ 2 / (σ₁ + σ₂)) * Real.log 2 then p.1 - σHarm σ₁ σ₂ * Real.log 2
      else p.2 - σ₂ * Real.log 2 := by rfl

/-- Equivariant shrinkage form of `expEst2PNLEEStar`:
`X₂ - min (σ₂ * log 2) (max D 0 + σHarm σ₁ σ₂ * log 2)`. -/
theorem expEst2PNLEEStar_eq_sub_min {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (p : ℝ × ℝ) :
    expEst2PNLEEStar σ₁ σ₂ p =
      p.2 - min (σ₂ * Real.log 2) (max (p.2 - p.1) 0 + σHarm σ₁ σ₂ * Real.log 2) := by
  rw [expEst2PNLEEStar_apply]
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt : σHarm σ₁ σ₂ * Real.log 2 ≤ σ₂ * Real.log 2 :=
    mul_le_mul_of_nonneg_right (σHarm_lt_snd hσ₁ hσ₂).le hlog_pos.le
  have hsub := sub_σHarm_snd hσ₁ hσ₂
  split_ifs with h1 h2
  · rw [max_eq_right (by linarith), zero_add, min_eq_right hlt]
  · rw [max_eq_left (by linarith), min_eq_right (by nlinarith)]; ring
  · have hge1 : 0 ≤ p.2 - p.1 := by linarith
    rw [max_eq_left hge1, min_eq_left (by nlinarith)]

/-- Unrestricted `PNLEE` optimality of `expEst2PNLEE σ₂` for `θ₂` in the exponential model. -/
theorem expEst2PNLEE_isGenPitmanNearest {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {W : ℝ → ℝ} (hW : IsGeneralLocationLoss W) (hWc : ContinuousAt W 0) :
    IsGenPitmanNearest (bivariateLocationMeasure (bivariateExpZeroPDF σ₁ σ₂))
      (fun θ a ↦ W (a - θ.2)) Set.univ {fun p : ℝ × ℝ ↦ p.2 - c | c : ℝ} (expEst2PNLEE σ₂) := by
  have hd := isBivariateDensity_bivariateExpZeroPDF hσ₁ hσ₂
  have _ := fun θ ↦ isProbabilityMeasure_bivariateLocationMeasure hd θ
  have _ := isProbabilityMeasure_expMeasure (inv_pos.2 hσ₁)
  have _ := isProbabilityMeasure_expMeasure (inv_pos.2 hσ₂)
  have hlaw : ∀ θ : ℝ × ℝ, HasLaw (fun p : ℝ × ℝ ↦ p.2 - θ.2) (expMeasure σ₂⁻¹)
      (bivariateLocationMeasure (bivariateExpZeroPDF σ₁ σ₂) θ) := fun θ ↦
    ⟨(measurable_snd.sub_const θ.2).aemeasurable, by
      rw [bivariateLocationMeasure_bivariateExpZeroPDF_eq_map hσ₁ hσ₂ θ,
        Measure.map_map (by fun_prop) (by fun_prop),
        show (fun p : ℝ × ℝ ↦ p.2 - θ.2) ∘ (fun z : ℝ × ℝ ↦ (θ.1 + z.1, θ.2 + z.2)) =
          Prod.snd from funext fun _ ↦ by simp,
        Measure.map_snd_prod, measure_univ, one_smul]⟩
  simpa only [expEst2PNLEE_def, quantile_expMeasure_half hσ₂] using
    pnlee_isGenPitmanNearest_const (τ := Prod.snd) (X := Prod.snd) hlaw
      (by rw [quantile_expMeasure_half hσ₂]; exact hasStrictMedianNeighborhood_expMeasure_half hσ₂)
      hW hWc Set.univ

/-- **Example 3.2.2 (i)**: `expEst2RMLEStar` is uniformly strictly generalized Pitman nearer to
`θ₂` than `expEst2RMLE` on `orderedLocationSet`. -/
theorem expEst2RMLEStar_nearer_rmle {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {W : ℝ → ℝ} (hW : IsGeneralLocationLoss W) (hWc : ContinuousAt W 0) :
    IsGenPitmanNearerEverywhere (bivariateLocationMeasure (bivariateExpZeroPDF σ₁ σ₂))
      (fun θ a ↦ W (a - θ.2)) orderedLocationSet (expEst2RMLEStar σ₁ σ₂) expEst2RMLE := by
  have hd := isBivariateDensity_bivariateExpZeroPDF hσ₁ hσ₂
  let l : ℝ → ℝ := fun _ ↦ σHarm σ₁ σ₂ * Real.log 2
  let u : ℝ → ℝ := fun t ↦ max t 0 + σHarm σ₁ σ₂ * Real.log 2
  have hc_pos : 0 < σHarm σ₁ σ₂ * Real.log 2 :=
    mul_pos (σHarm_pos hσ₁ hσ₂) (Real.log_pos (by norm_num))
  have hdom := location_second_pnlee_nearer hd hW hWc
    (fun lam _ t _ ↦ hasStrictMedianNeighborhood_locCondMeasure2_bivariateExpZeroPDF hσ₁ hσ₂ lam t)
    (0 : ℝ) (measurable_const : Measurable l)
    ((measurable_id'.max measurable_const).add_const _ : Measurable u)
    (exp_locCondMedian2_bounds hσ₁ hσ₂) fun θ _ ↦ by
      rw [show {p : ℝ × ℝ | l (p.2 - p.1) ≤ 0 ∧ 0 ≤ u (p.2 - p.1)} = ∅ from by
        ext p; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨hl0, _⟩; dsimp [l] at hl0; linarith]
      simp
  have heq1 : (fun p : ℝ × ℝ ↦ p.2 - max (l (p.2 - p.1)) (min 0 (u (p.2 - p.1)))) =
      expEst2RMLEStar σ₁ σ₂ := funext fun p ↦ by
    have hu0 : 0 ≤ u (p.2 - p.1) := by dsimp [u]; positivity
    simp [l, min_eq_left hu0, max_eq_left hc_pos.le]
  rwa [heq1, show (fun p : ℝ × ℝ ↦ p.2 - (0 : ℝ)) = expEst2RMLE from funext fun _ ↦ by simp]
    at hdom

/-- **Example 3.2.2 (iii)** (repaired cutoff `<` vs `≥`): any measurable intermediate shift `ψ₂₀`
between `u^{(2)}(t)` and `σ₂ * log 2` below `(σ₂ ^ 2 / (σ₁ + σ₂)) * log 2` (and equal to
`σ₂ * log 2` at and above the cutoff) yields an estimator `GPN`-nearer to `θ₂` than
`expEst2PNLEE σ₂`. -/
theorem expEst2_intermediate_nearer_pnlee {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {W : ℝ → ℝ} (hW : IsGeneralLocationLoss W) (hWc : ContinuousAt W 0)
    {ψ₂₀ : ℝ → ℝ} (hψ₂₀ : Measurable ψ₂₀)
    (hlt : ∀ t < (σ₂ ^ 2 / (σ₁ + σ₂)) * Real.log 2,
      max 0 t + σHarm σ₁ σ₂ * Real.log 2 ≤ ψ₂₀ t ∧ ψ₂₀ t < σ₂ * Real.log 2)
    (hge : ∀ t ≥ (σ₂ ^ 2 / (σ₁ + σ₂)) * Real.log 2, ψ₂₀ t = σ₂ * Real.log 2) :
    IsGenPitmanNearerEverywhere (bivariateLocationMeasure (bivariateExpZeroPDF σ₁ σ₂))
      (fun θ a ↦ W (a - θ.2)) orderedLocationSet
      (fun p ↦ p.2 - ψ₂₀ (p.2 - p.1)) (expEst2PNLEE σ₂) := by
  have hd := isBivariateDensity_bivariateExpZeroPDF hσ₁ hσ₂
  let u : ℝ → ℝ := fun t ↦ max t 0 + σHarm σ₁ σ₂ * Real.log 2
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos_cut : 0 < σ₂ ^ 2 / (σ₁ + σ₂) * Real.log 2 := by positivity
  have hcut : ∀ t, u t < σ₂ * Real.log 2 ↔ t < (σ₂ ^ 2 / (σ₁ + σ₂)) * Real.log 2 := fun t ↦ by
    have hsub := sub_σHarm_snd hσ₁ hσ₂; dsimp [u]
    rcases le_or_gt t 0 with ht | ht
    · rw [max_eq_right ht, zero_add]
      exact iff_of_true (mul_lt_mul_of_pos_right (σHarm_lt_snd hσ₁ hσ₂) hlog_pos) (by linarith)
    · rw [max_eq_left ht.le]; constructor <;> intro h <;> nlinarith
  refine location_second_cor_upper hd hW hWc
    (fun lam _ t _ ↦ hasStrictMedianNeighborhood_locCondMeasure2_bivariateExpZeroPDF hσ₁ hσ₂ lam t)
    measurable_const hψ₂₀ (fun lam hlam t ht ↦ (exp_locCondMedian2_bounds hσ₁ hσ₂ lam hlam t ht).2)
    ?_ ?_ ?_
  · intro t ht; rw [max_comm t 0]; exact hlt t ((hcut t).1 ht)
  · exact fun t ht ↦ hge t (not_lt.1 ((hcut t).not.1 (not_lt.2 ht)))
  · intro θ _
    rw [show {p : ℝ × ℝ | σ₂ * Real.log 2 ≤ u (p.2 - p.1)} =
        {p : ℝ × ℝ | (σ₂ ^ 2 / (σ₁ + σ₂)) * Real.log 2 ≤ p.2 - p.1} from by
      ext p; simp only [mem_ofPred_eq, ← not_lt, hcut]]
    exact bivariateLocation_diff_Ici_lt_one hσ₁ hσ₂ θ _

/-- **Example 3.2.2 (ii)**: `expEst2PNLEEStar` is uniformly strictly generalized Pitman nearer to
`θ₂` than `expEst2PNLEE` on `orderedLocationSet`. -/
theorem expEst2PNLEEStar_nearer_pnlee {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {W : ℝ → ℝ} (hW : IsGeneralLocationLoss W) (hWc : ContinuousAt W 0) :
    IsGenPitmanNearerEverywhere (bivariateLocationMeasure (bivariateExpZeroPDF σ₁ σ₂))
      (fun θ a ↦ W (a - θ.2)) orderedLocationSet (expEst2PNLEEStar σ₁ σ₂) (expEst2PNLEE σ₂) := by
  let ψ₂₀ : ℝ → ℝ := fun t ↦ min (σ₂ * Real.log 2) (max t 0 + σHarm σ₁ σ₂ * Real.log 2)
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsub := sub_σHarm_snd hσ₁ hσ₂
  have hdom := expEst2_intermediate_nearer_pnlee hσ₁ hσ₂ hW hWc
    (measurable_const.min ((measurable_id'.max measurable_const).add_const _) : Measurable ψ₂₀)
    (fun t ht ↦ by
      have hlt : max 0 t + σHarm σ₁ σ₂ * Real.log 2 < σ₂ * Real.log 2 := by
        rcases le_or_gt t 0 with ht0 | ht0
        · rw [max_eq_left ht0, zero_add]
          exact mul_lt_mul_of_pos_right (σHarm_lt_snd hσ₁ hσ₂) hlog_pos
        · rw [max_eq_right ht0.le]; nlinarith
      rw [max_comm t 0, min_eq_right hlt.le]; exact ⟨le_rfl, hlt⟩)
    (fun t ht ↦ by
      have hpos_cut : 0 ≤ σ₂ ^ 2 / (σ₁ + σ₂) * Real.log 2 := by positivity
      rw [max_eq_left (by linarith : 0 ≤ t), min_eq_left (by nlinarith)])
  rwa [show (fun p : ℝ × ℝ ↦ p.2 - ψ₂₀ (p.2 - p.1)) = expEst2PNLEEStar σ₁ σ₂ from
    funext fun p ↦ (expEst2PNLEEStar_eq_sub_min hσ₁ hσ₂ p).symm] at hdom

end Example3_2_2

end Papers.arxiv_2209_10803

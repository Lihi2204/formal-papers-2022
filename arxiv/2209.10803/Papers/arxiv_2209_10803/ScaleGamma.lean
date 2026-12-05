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
public import Mathlib.Probability.Distributions.Gamma

import PaperLib.Probability.Distributions.GammaMedian.ChenRubin
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gamma.Quantile

/-!
# Gamma Scale Models: Examples 4.1.1 and 4.2.1

Formalization of Examples 4.1.1 (`Paper4.tex` L809–850) and 4.2.1 (`Paper4.tex` L988–999) in
Garg and Misra (`arXiv:2209.10803`): independent `Gamma(αᵢ, 1)` scale observations `(X₁, X₂)`
under `0 < θ₁ ≤ θ₂`, Chen–Rubin bounds and strict monotonicity of `gammaMedian α`, conditional
gamma laws given `D = X₂ / X₁`, and `GPN` dominance theorems for `θ₁` and `θ₂`. Example 4.1.1
`(iii)` requires `gammaMedian (α₁ + α₂) ≠ α₁` (in particular `1 / 3 ≤ α₂`; Erratum #4) plus
`ContinuousAt W 1` from Lemma 4.1.
-/

public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Filter TauCeti TauCeti.Probability
open scoped ENNReal Topology
namespace Papers.arxiv_2209_10803

section GammaDensityAndMedians
/-- Baseline joint density of independent `Gamma(α₁, 1)` and `Gamma(α₂, 1)` on `(0, ∞)²`. -/
def bivariateGammaZeroPDF (α₁ α₂ : ℝ) (p : ℝ × ℝ) : ℝ :=
  if 0 < p.1 ∧ 0 < p.2 then gammaPDFReal α₁ 1 p.1 * gammaPDFReal α₂ 1 p.2 else 0
/-- Function-level unfolding lemma for `bivariateGammaZeroPDF`. -/
theorem bivariateGammaZeroPDF_def (α₁ α₂ : ℝ) : bivariateGammaZeroPDF α₁ α₂ = fun p ↦
    if 0 < p.1 ∧ 0 < p.2 then gammaPDFReal α₁ 1 p.1 * gammaPDFReal α₂ 1 p.2 else 0 := by rfl
/-- Pointwise unfolding lemma for `bivariateGammaZeroPDF`. -/
@[simp] theorem bivariateGammaZeroPDF_apply (α₁ α₂ : ℝ) (p : ℝ × ℝ) : bivariateGammaZeroPDF
    α₁ α₂ p = if 0 < p.1 ∧ 0 < p.2 then gammaPDFReal α₁ 1 p.1 * gammaPDFReal α₂ 1 p.2 else 0 :=
  by rfl
/-- `bivariateGammaZeroPDF` is Borel measurable. -/
theorem measurable_bivariateGammaZeroPDF (α₁ α₂ : ℝ) : Measurable (bivariateGammaZeroPDF α₁ α₂) :=
  Measurable.ite (measurableSet_Ioi.prod measurableSet_Ioi) (((measurable_gammaPDFReal α₁ 1).comp
    measurable_fst).mul ((measurable_gammaPDFReal α₂ 1).comp measurable_snd)) measurable_const
/-- `bivariateGammaZeroPDF` is nonnegative whenever `0 < α₁` and `0 < α₂`. -/
theorem bivariateGammaZeroPDF_nonneg {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (p : ℝ × ℝ) :
    0 ≤ bivariateGammaZeroPDF α₁ α₂ p :=
  (bivariateGammaZeroPDF_apply α₁ α₂ p).symm ▸ ite_nonneg (mul_nonneg
    (gammaPDFReal_nonneg hα₁ one_pos p.1) (gammaPDFReal_nonneg hα₂ one_pos p.2)) le_rfl
/-- `bivariateGammaZeroPDF` is strictly positive on `(0, ∞) × (0, ∞)`. -/
theorem bivariateGammaZeroPDF_pos {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) {p : ℝ × ℝ}
    (hp₁ : 0 < p.1) (hp₂ : 0 < p.2) : 0 < bivariateGammaZeroPDF α₁ α₂ p := by
  rw [bivariateGammaZeroPDF_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hp₁, hp₂⟩ h]
  exact mul_pos (gammaPDFReal_pos hα₁ one_pos hp₁) (gammaPDFReal_pos hα₂ one_pos hp₂)
private lemma gammaPDFReal_Ioi_ae_eq (α r : ℝ) :
    (fun x : ℝ ↦ if 0 < x then gammaPDFReal α r x else 0) =ᵐ[volume] gammaPDFReal α r :=
  ((volume : Measure ℝ).ae_ne 0).mono fun _ hx ↦ (lt_or_gt_of_ne hx).elim
    (fun h ↦ by simp [h.not_gt, gammaPDFReal, h.not_ge]) fun h ↦ by simp [h]
private lemma integral_gammaPDFReal_eq_one {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ x, gammaPDFReal a r x = 1 := by
  have _ := isProbabilityMeasure_gammaMeasure ha hr
  simpa using (integral_gammaMeasure_eq ha hr (fun _ ↦ (1 : ℝ))).symm
private lemma integral_Ioi_gammaPDFReal_eq_one {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ x in Ioi (0 : ℝ), gammaPDFReal a r x = 1 := by
  rw [← integral_Ici_eq_integral_Ioi, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
    by simp [gammaPDFReal, not_le.2 (by simpa using hx : x < 0)]]
  exact integral_gammaPDFReal_eq_one ha hr
/-- `bivariateGammaZeroPDF α₁ α₂` is a bivariate positive density for `0 < α₁, 0 < α₂`. -/
theorem isBivariatePosDensity_bivariateGammaZeroPDF {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    IsBivariatePosDensity (bivariateGammaZeroPDF α₁ α₂) := by
  let g (a x : ℝ) := if 0 < x then gammaPDFReal a 1 x else 0
  refine isBivariatePosDensity_iff.2 ⟨bivariateGammaZeroPDF_nonneg hα₁ hα₂, fun p hp ↦ by
    rw [bivariateGammaZeroPDF_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (by simpa using hp)],
    measurable_bivariateGammaZeroPDF α₁ α₂, ?_⟩
  rw [show bivariateGammaZeroPDF α₁ α₂ = fun p : ℝ × ℝ ↦ g α₁ p.1 * g α₂ p.2 from funext fun p ↦
      by by_cases h1 : 0 < p.1 <;> by_cases h2 : 0 < p.2 <;> simp [g, h1, h2],
    Measure.volume_eq_prod, integral_prod_mul (g α₁) (g α₂), integral_congr_ae
      (gammaPDFReal_Ioi_ae_eq α₁ 1), integral_congr_ae (gammaPDFReal_Ioi_ae_eq α₂ 1),
    integral_gammaPDFReal_eq_one hα₁ one_pos, integral_gammaPDFReal_eq_one hα₂ one_pos, mul_one]
/-- `bivariateScaleMeasure (bivariateGammaZeroPDF α₁ α₂) θ` is the coordinatewise scaling of
`(gammaMeasure α₁ 1).prod (gammaMeasure α₂ 1)` by `(θ.1, θ.2)`. -/
theorem bivariateScaleMeasure_bivariateGammaZeroPDF_eq_map {α₁ α₂ : ℝ} (hα₁ : 0 < α₁)
    {θ : ℝ × ℝ} (hθ : 0 < θ.1 ∧ 0 < θ.2) : bivariateScaleMeasure (bivariateGammaZeroPDF α₁ α₂)
      θ = ((gammaMeasure α₁ 1).prod (gammaMeasure α₂ 1)).map (fun z ↦ (θ.1 * z.1, θ.2 * z.2)) := by
  rw [bivariateScaleMeasure_eq_map hθ]; congr 1
  rw [gammaMeasure_eq_withDensity_ofReal α₁ 1, gammaMeasure_eq_withDensity_ofReal α₂ 1,
    Measure.volume_eq_prod, prod_withDensity (measurable_gammaPDFReal α₁ 1).ennreal_ofReal
      (measurable_gammaPDFReal α₂ 1).ennreal_ofReal]
  refine withDensity_congr_ae ?_; filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (gammaPDFReal_Ioi_ae_eq α₁ 1), Measure.quasiMeasurePreserving_snd.ae
    (gammaPDFReal_Ioi_ae_eq α₂ 1)] with q hq₁ hq₂
  rw [← hq₁, ← hq₂, bivariateGammaZeroPDF_apply]
  by_cases h1 : 0 < q.1 <;> by_cases h2 : 0 < q.2 <;>
    simp [h1, h2, ENNReal.ofReal_mul (gammaPDFReal_nonneg hα₁ one_pos q.1)]
/-- Median `ν(α)` of the unit-rate `Gamma(α, 1)` distribution. -/
def gammaMedian (α : ℝ) : ℝ := (gammaMeasure α 1).quantile (1 / 2)
/-- Unfolding lemma for `gammaMedian`. -/
theorem gammaMedian_def (α : ℝ) : gammaMedian α = (gammaMeasure α 1).quantile (1 / 2) := by rfl
/-- `gammaMedian α` is strictly positive whenever `0 < α`. -/
theorem gammaMedian_pos {α : ℝ} (hα : 0 < α) : 0 < gammaMedian α := by
  rw [gammaMedian_def, ← inverseRegularizedGamma_eq_quantile hα]
  exact inverseRegularizedGamma_pos hα ⟨by norm_num, by norm_num⟩
/-- Chen–Rubin lower bound: `α - 1 / 3 < gammaMedian α` for `0 < α`. -/
theorem sub_one_third_lt_gammaMedian {α : ℝ} (hα : 0 < α) : α - 1 / 3 < gammaMedian α :=
  sub_one_third_lt_quantile_gammaMeasure_one_one_half hα
/-- Chen–Rubin upper bound: `gammaMedian α < α` for `0 < α`. -/
theorem gammaMedian_lt_self {α : ℝ} (hα : 0 < α) : gammaMedian α < α :=
  quantile_gammaMeasure_one_one_half_lt_self hα
/-- Concrete median at unit shape: `gammaMedian 1 = Real.log 2`. -/
theorem gammaMedian_one : gammaMedian 1 = Real.log 2 := quantile_gammaMeasure_one_one_one_half
/-- Strict monotonicity of `gammaMedian`: `gammaMedian α₁ < gammaMedian (α₁ + α₂)`. -/
theorem gammaMedian_lt_gammaMedian_add {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    gammaMedian α₁ < gammaMedian (α₁ + α₂) := by
  have hα₁₂ := add_pos hα₁ hα₂; have _ := isProbabilityMeasure_gammaMeasure hα₁ one_pos
  have _ := isProbabilityMeasure_gammaMeasure hα₂ one_pos
  have _ := isProbabilityMeasure_gammaMeasure hα₁₂ one_pos
  let μ := gammaMeasure α₁ 1; let ν := gammaMeasure α₂ 1; let m := gammaMedian α₁
  have hcdf_m : regularizedGamma α₁ m = 1 / 2 := by
    dsimp only [m]; rw [gammaMedian_def, ← inverseRegularizedGamma_eq_quantile hα₁]
    exact regularizedGamma_inverseRegularizedGamma hα₁ ⟨by norm_num, by norm_num⟩
  let f : ℝ → ℝ := fun y ↦ cdf μ (m - y)
  have hf_int : Integrable f ν := Integrable.of_bound ((monotone_cdf μ).measurable.comp
    (measurable_const.sub measurable_id)).aestronglyMeasurable 1 (ae_of_all ν fun _ ↦ by
      rw [Real.norm_of_nonneg (cdf_nonneg μ _)]; exact cdf_le_one μ _)
  have hlt : ∀ᵐ y ∂ν, f y < 1 / 2 := (ae_pos_gammaMeasure α₂ 1).mono fun y hy ↦ by
    dsimp only [f]; rw [cdf_gammaMeasure_eq hα₁ one_pos, one_mul]
    rcases le_or_gt (m - y) 0 with hmy | hmy
    · rw [regularizedGamma_eq_zero_of_nonpos_right α₁ hmy]; norm_num
    · exact (strictMonoOn_regularizedGamma hα₁ hmy.le (gammaMedian_pos hα₁).le
        (sub_lt_self m hy)).trans_eq hcdf_m
  have hdiff : 0 < ∫ y, (1 / 2 - f y) ∂ν := (integral_pos_iff_support_of_nonneg_ae
    (hlt.mono fun _ hy ↦ sub_nonneg.2 hy.le) ((integrable_const (1 / 2 : ℝ)).sub hf_int)).2 <| by
      rw [measure_congr (hlt.mono fun _ hy ↦ by simpa [Function.mem_support] using
        (sub_pos.2 hy).ne' : Function.support _ =ᵐ[ν] univ), measure_univ]; exact zero_lt_one
  rw [integral_sub (integrable_const (1 / 2 : ℝ)) hf_int, integral_const, probReal_univ,
    smul_eq_mul, one_mul] at hdiff
  have hcdf_lt : regularizedGamma (α₁ + α₂) m < 1 / 2 := by
    have h_int : (fun y ↦ μ ((fun x ↦ (x, y)) ⁻¹' (fun p ↦ p.1 + p.2) ⁻¹' Iic m)) =
        fun y ↦ ENNReal.ofReal (f y) := funext fun y ↦ by
      rw [show (fun x ↦ (x, y)) ⁻¹' (fun p ↦ p.1 + p.2) ⁻¹' Iic m = Iic (m - y) by
        ext; simp [le_sub_iff_add_le], ← ENNReal.ofReal_toReal (measure_ne_top μ _),
        ← measureReal_def, ← cdf_eq_real]
    rw [← one_mul m, ← measureReal_Iic_gammaMeasure hα₁₂ one_pos,
      ← gammaMeasure_conv_gammaMeasure hα₁ hα₂ one_pos, measureReal_def, Measure.conv,
      Measure.map_apply measurable_add measurableSet_Iic, Measure.prod_apply_symm
        (measurable_add measurableSet_Iic), h_int, ← ofReal_integral_eq_lintegral_ofReal hf_int
        (ae_of_all ν fun _ ↦ cdf_nonneg μ _), ENNReal.toReal_ofReal (integral_nonneg fun _ ↦
        cdf_nonneg μ _)]; linarith
  rw [gammaMedian_def (α₁ + α₂), ← inverseRegularizedGamma_eq_quantile hα₁₂]
  exact (lt_inverseRegularizedGamma_iff hα₁₂ ⟨by norm_num, by norm_num⟩).2 hcdf_lt
private lemma slice1_bivariateGammaZeroPDF_eq {α₁ α₂ lam t y : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hlam : 0 < lam) (ht : 0 < t) (hy : 0 < y) : (y / lam) * bivariateGammaZeroPDF α₁ α₂ (y,
      y * t / lam) = (lam⁻¹ * (t / lam) ^ (α₂ - 1) * Real.Gamma (α₁ + α₂) / (Real.Gamma α₁ *
        Real.Gamma α₂ * (1 + t / lam) ^ (α₁ + α₂))) * gammaPDFReal (α₁ + α₂) (1 + t / lam) y := by
  have hyt : 0 < y * t / lam := by positivity
  rw [bivariateGammaZeroPDF_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hy, hyt⟩ h,
    gammaPDFReal_of_nonneg hy.le, gammaPDFReal_of_nonneg hyt.le, gammaPDFReal_of_nonneg hy.le,
    Real.one_rpow, Real.one_rpow, mul_div_assoc y t lam,
    Real.mul_rpow hy.le (div_nonneg ht.le hlam.le)]
  have h2 : y * y ^ (α₁ - 1) * y ^ (α₂ - 1) = y ^ (α₁ + α₂ - 1) := by
    rw [← Real.rpow_one_add' hy.le (by linarith), ← Real.rpow_add hy]; congr 1; ring
  have h3 : Real.exp (-(1 * y)) * Real.exp (-(1 * (y * (t / lam)))) =
      Real.exp (-((1 + t / lam) * y)) := by rw [← Real.exp_add]; congr 1; ring
  have hG₁ := (Real.Gamma_pos_of_pos hα₁).ne'; have hG₂ := (Real.Gamma_pos_of_pos hα₂).ne'
  have hG₁₂ := (Real.Gamma_pos_of_pos (add_pos hα₁ hα₂)).ne'
  rw [show (y / lam) * ((1 / Real.Gamma α₁ * y ^ (α₁ - 1) * Real.exp (-(1 * y))) * (1 /
      Real.Gamma α₂ * (y ^ (α₂ - 1) * (t / lam) ^ (α₂ - 1)) * Real.exp (-(1 * (y * (t / lam))))))
      = (lam⁻¹ * (t / lam) ^ (α₂ - 1) / (Real.Gamma α₁ * Real.Gamma α₂)) * (y * y ^ (α₁ - 1) *
        y ^ (α₂ - 1)) * (Real.exp (-(1 * y)) * Real.exp (-(1 * (y * (t / lam))))) by field_simp,
    h2, h3]; field_simp
private lemma slice2_bivariateGammaZeroPDF_eq {α₁ α₂ lam t s : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hlam : 0 < lam) (ht : 0 < t) (hs : 0 < s) : (lam * s / t ^ 2) * bivariateGammaZeroPDF α₁ α₂
      (lam * s / t, s) = ((lam / t ^ 2) * (lam / t) ^ (α₁ - 1) * Real.Gamma (α₁ + α₂) /
        (Real.Gamma α₁ * Real.Gamma α₂ * (1 + lam / t) ^ (α₁ + α₂))) *
        gammaPDFReal (α₁ + α₂) (1 + lam / t) s := by
  have h1 := congrArg ((lam / t) * ·) (slice1_bivariateGammaZeroPDF_eq hα₂ hα₁ ht hlam hs)
  have hpdf : bivariateGammaZeroPDF α₂ α₁ (s, s * lam / t) =
      bivariateGammaZeroPDF α₁ α₂ (lam * s / t, s) := by
    simp only [bivariateGammaZeroPDF_apply, and_comm, mul_comm s lam, mul_comm]
  rw [hpdf, ← mul_assoc, show (lam / t) * (s / t) = lam * s / t ^ 2 by ring, ← mul_assoc,
    add_comm α₂ α₁] at h1
  rw [h1]; congr 1
  field_simp [(Real.Gamma_pos_of_pos hα₁).ne', (Real.Gamma_pos_of_pos hα₂).ne',
    (Real.Gamma_pos_of_pos (add_pos hα₁ hα₂)).ne', (by positivity : (1 + lam / t) ^ (α₁ + α₂) ≠ 0)]
/-- Marginal density `scaleDiffPDF` of `D = X₂ / X₁` in the bivariate gamma model. -/
theorem scaleDiffPDF_bivariateGammaZeroPDF_eq {α₁ α₂ lam t : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hlam : 0 < lam) (ht : 0 < t) : scaleDiffPDF (bivariateGammaZeroPDF α₁ α₂) lam t =
      lam⁻¹ * (t / lam) ^ (α₂ - 1) * Real.Gamma (α₁ + α₂) /
        (Real.Gamma α₁ * Real.Gamma α₂ * (1 + t / lam) ^ (α₁ + α₂)) := by
  rw [scaleDiffPDF_of_pos ht hlam, setIntegral_congr_fun measurableSet_Ioi
      (fun _ hy ↦ slice1_bivariateGammaZeroPDF_eq hα₁ hα₂ hlam ht hy),
    integral_const_mul, integral_Ioi_gammaPDFReal_eq_one (add_pos hα₁ hα₂) (by positivity), mul_one]
/-- `scaleDiffPDF` of `bivariateGammaZeroPDF` is strictly positive for all `0 < lam, 0 < t`. -/
theorem scaleDiffPDF_bivariateGammaZeroPDF_pos {α₁ α₂ lam t : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hlam : 0 < lam) (ht : 0 < t) : 0 < scaleDiffPDF (bivariateGammaZeroPDF α₁ α₂) lam t := by
  rw [scaleDiffPDF_bivariateGammaZeroPDF_eq hα₁ hα₂ hlam ht]
  have _ := Real.Gamma_pos_of_pos hα₁; have _ := Real.Gamma_pos_of_pos hα₂
  have _ := Real.Gamma_pos_of_pos (add_pos hα₁ hα₂); positivity
private lemma scaleDiffPDF_bivariateGammaZeroPDF_eq_norm2 {α₁ α₂ lam t : ℝ} (hα₁ : 0 < α₁)
    (hα₂ : 0 < α₂) (hlam : 0 < lam) (ht : 0 < t) :
    scaleDiffPDF (bivariateGammaZeroPDF α₁ α₂) lam t = (lam / t ^ 2) * (lam / t) ^ (α₁ - 1) *
      Real.Gamma (α₁ + α₂) / (Real.Gamma α₁ * Real.Gamma α₂ * (1 + lam / t) ^ (α₁ + α₂)) := by
  rw [← integral_snd_change_eq_scaleDiffPDF _ hlam ht, setIntegral_congr_fun measurableSet_Ioi
      (fun _ hs ↦ slice2_bivariateGammaZeroPDF_eq hα₁ hα₂ hlam ht hs),
    integral_const_mul, integral_Ioi_gammaPDFReal_eq_one (add_pos hα₁ hα₂) (by positivity), mul_one]
private lemma withDensity_eq_gammaMeasure {f : ℝ → ℝ} {a r : ℝ} (hf0 : ∀ s < 0, f s = 0)
    (hfpos : ∀ s > 0, f s = gammaPDFReal a r s) :
    volume.withDensity (fun s ↦ ENNReal.ofReal (f s)) = gammaMeasure a r :=
  (gammaMeasure_eq_withDensity_ofReal a r).symm ▸ withDensity_congr_ae
    (((volume : Measure ℝ).ae_ne 0).mono fun s hs ↦ (lt_or_gt_of_ne hs).elim
      (fun h ↦ by simp [hf0 s h, gammaPDFReal, h.not_ge]) fun h ↦ congrArg _ (hfpos s h))
private lemma quantile_gammaMeasure_eq_div {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (gammaMeasure a r).quantile (1 / 2) = gammaMedian a / r := by
  rw [quantile_gammaMeasure ha hr, inverseRegularizedGamma_eq_quantile ha, gammaMedian_def]
/-- Conditional p.d.f. `scaleCondPDF1` of `Z₁` given `D = t` on `(0, ∞)`. -/
theorem scaleCondPDF1_bivariateGammaZeroPDF_of_pos {α₁ α₂ lam t s : ℝ} (hα₁ : 0 < α₁)
    (hα₂ : 0 < α₂) (hlam : 0 < lam) (ht : 0 < t) (hs : 0 < s) : scaleCondPDF1
    (bivariateGammaZeroPDF α₁ α₂) lam t s = gammaPDFReal (α₁ + α₂) (1 + t / lam) s := by
  rw [scaleCondPDF1_of_pos hs ht hlam, slice1_bivariateGammaZeroPDF_eq hα₁ hα₂ hlam ht hs,
    scaleDiffPDF_bivariateGammaZeroPDF_eq hα₁ hα₂ hlam ht, mul_div_cancel_left₀ _
      ((scaleDiffPDF_bivariateGammaZeroPDF_eq hα₁ hα₂ hlam ht).symm ▸
        scaleDiffPDF_bivariateGammaZeroPDF_pos hα₁ hα₂ hlam ht).ne']
/-- Conditional law of `Z₁` given `D = t` is `gammaMeasure (α₁ + α₂) (1 + t / λ)`. -/
theorem scaleCondMeasure1_bivariateGammaZeroPDF_eq {α₁ α₂ lam t : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hlam : 0 < lam) (ht : 0 < t) : scaleCondMeasure1 (bivariateGammaZeroPDF α₁ α₂) lam t =
      gammaMeasure (α₁ + α₂) (1 + t / lam) :=
  scaleCondMeasure1_def .. ▸ withDensity_eq_gammaMeasure
    (fun s h ↦ by simp [scaleCondPDF1_def, h.not_gt])
    (fun _ h ↦ scaleCondPDF1_bivariateGammaZeroPDF_of_pos hα₁ hα₂ hlam ht h)
/-- Conditional median `m_λ^{(1)}(t)` equals `gammaMedian (α₁ + α₂) / (1 + t / λ)`. -/
theorem scaleCondMedian1_bivariateGammaZeroPDF_eq {α₁ α₂ lam t : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hlam : 0 < lam) (ht : 0 < t) : scaleCondMedian1 (bivariateGammaZeroPDF α₁ α₂) lam t =
      gammaMedian (α₁ + α₂) / (1 + t / lam) :=
  (scaleCondMedian1_def ..).trans <| (scaleCondMeasure1_bivariateGammaZeroPDF_eq hα₁ hα₂ hlam ht
    ▸ quantile_gammaMeasure_eq_div (add_pos hα₁ hα₂) (by positivity))
/-- Conditional p.d.f. `scaleCondPDF2` of `Z₂` given `D = t` on `(0, ∞)`. -/
theorem scaleCondPDF2_bivariateGammaZeroPDF_of_pos {α₁ α₂ lam t s : ℝ} (hα₁ : 0 < α₁)
    (hα₂ : 0 < α₂) (hlam : 0 < lam) (ht : 0 < t) (hs : 0 < s) : scaleCondPDF2
    (bivariateGammaZeroPDF α₁ α₂) lam t s = gammaPDFReal (α₁ + α₂) (1 + lam / t) s := by
  rw [scaleCondPDF2_of_pos hs ht hlam, slice2_bivariateGammaZeroPDF_eq hα₁ hα₂ hlam ht hs,
    scaleDiffPDF_bivariateGammaZeroPDF_eq_norm2 hα₁ hα₂ hlam ht, mul_div_cancel_left₀ _
      ((scaleDiffPDF_bivariateGammaZeroPDF_eq_norm2 hα₁ hα₂ hlam ht).symm ▸
        scaleDiffPDF_bivariateGammaZeroPDF_pos hα₁ hα₂ hlam ht).ne']
/-- Conditional law of `Z₂` given `D = t` is `gammaMeasure (α₁ + α₂) (1 + λ / t)`. -/
theorem scaleCondMeasure2_bivariateGammaZeroPDF_eq {α₁ α₂ lam t : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hlam : 0 < lam) (ht : 0 < t) : scaleCondMeasure2 (bivariateGammaZeroPDF α₁ α₂) lam t =
      gammaMeasure (α₁ + α₂) (1 + lam / t) :=
  scaleCondMeasure2_def .. ▸ withDensity_eq_gammaMeasure
    (fun s h ↦ by simp [scaleCondPDF2_def, h.not_gt])
    (fun _ h ↦ scaleCondPDF2_bivariateGammaZeroPDF_of_pos hα₁ hα₂ hlam ht h)
/-- Conditional median `m_λ^{(2)}(t)` equals `gammaMedian (α₁ + α₂) / (1 + λ / t)`. -/
theorem scaleCondMedian2_bivariateGammaZeroPDF_eq {α₁ α₂ lam t : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hlam : 0 < lam) (ht : 0 < t) : scaleCondMedian2 (bivariateGammaZeroPDF α₁ α₂) lam t =
      gammaMedian (α₁ + α₂) / (1 + lam / t) :=
  (scaleCondMedian2_def ..).trans <| (scaleCondMeasure2_bivariateGammaZeroPDF_eq hα₁ hα₂ hlam ht
    ▸ quantile_gammaMeasure_eq_div (add_pos hα₁ hα₂) (by positivity))
/-- Equivalent form of `scaleCondMedian2`: `(t / (λ + t)) * gammaMedian (α₁ + α₂)`. -/
theorem scaleCondMedian2_bivariateGammaZeroPDF_eq' {α₁ α₂ lam t : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hlam : 0 < lam) (ht : 0 < t) : scaleCondMedian2 (bivariateGammaZeroPDF α₁ α₂) lam t =
      (t / (lam + t)) * gammaMedian (α₁ + α₂) := by
  rw [scaleCondMedian2_bivariateGammaZeroPDF_eq hα₁ hα₂ hlam ht]; field_simp [ht.ne']; ring
private lemma hasStrictMedianNeighborhood_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    HasStrictMedianNeighborhood (gammaMeasure a r) ((gammaMeasure a r).quantile (1 / 2)) :=
  (gammaMeasure_eq_withDensity_ofReal a r).symm ▸
    hasStrictMedianNeighborhood_withDensity_of_pos_Ioo (a := 0)
      (b := (gammaMeasure a r).quantile (1 / 2) + 1) (measurable_gammaPDFReal a r)
      ⟨(quantile_gammaMeasure_eq_div ha hr).symm ▸ div_pos (gammaMedian_pos ha) hr, lt_add_one _⟩
      fun _ hx ↦ gammaPDFReal_pos ha hr hx.1
/-- `scaleCondMeasure1` has a strict median neighborhood at `scaleCondMedian1`. -/
theorem hasStrictMedianNeighborhood_scaleCondMeasure1_bivariateGammaZeroPDF {α₁ α₂ lam t : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam : 0 < lam) (ht : 0 < t) :
    HasStrictMedianNeighborhood (scaleCondMeasure1 (bivariateGammaZeroPDF α₁ α₂) lam t)
      (scaleCondMedian1 (bivariateGammaZeroPDF α₁ α₂) lam t) :=
  scaleCondMedian1_def .. ▸ (scaleCondMeasure1_bivariateGammaZeroPDF_eq hα₁ hα₂ hlam ht).symm ▸
    hasStrictMedianNeighborhood_gammaMeasure (add_pos hα₁ hα₂) (by positivity)
/-- `scaleCondMeasure2` has a strict median neighborhood at `scaleCondMedian2`. -/
theorem hasStrictMedianNeighborhood_scaleCondMeasure2_bivariateGammaZeroPDF {α₁ α₂ lam t : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam : 0 < lam) (ht : 0 < t) :
    HasStrictMedianNeighborhood (scaleCondMeasure2 (bivariateGammaZeroPDF α₁ α₂) lam t)
      (scaleCondMedian2 (bivariateGammaZeroPDF α₁ α₂) lam t) :=
  scaleCondMedian2_def .. ▸ (scaleCondMeasure2_bivariateGammaZeroPDF_eq hα₁ hα₂ hlam ht).symm ▸
    hasStrictMedianNeighborhood_gammaMeasure (add_pos hα₁ hα₂) (by positivity)
/-- Every nonempty open interval `(a, b) ⊆ (0, ∞)` has positive `D = X₂ / X₁` probability. -/
theorem bivariateScale_bivariateGammaZeroPDF_ratio_Ioo_pos {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {θ : ℝ × ℝ} (hθ : 0 < θ.1 ∧ 0 < θ.2) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    0 < (bivariateScaleMeasure (bivariateGammaZeroPDF α₁ α₂) θ).real
      {p | p.2 / p.1 ∈ Ioo a b} := by
  have hd := isBivariatePosDensity_bivariateGammaZeroPDF hα₁ hα₂
  have hlam : 0 < θ.2 / θ.1 := div_pos hθ.2 hθ.1
  rw [bivariateScale_ratio_measureReal_eq hd hθ measurableSet_Ioo]
  refine (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun t ↦
    scaleDiffPDF_nonneg hd.nonneg _ t) ((integrableOn_scaleDiffPDF hd hlam).mono_set
    inter_subset_left)).2 <| lt_of_lt_of_le (by simp [hab]) (measure_mono (fun t ht ↦
      ⟨(scaleDiffPDF_bivariateGammaZeroPDF_pos hα₁ hα₂ hlam (ha.trans_lt ht.1)).ne',
        ⟨ha.trans_lt ht.1, ht⟩⟩ : Ioo a b ⊆ Function.support (scaleDiffPDF
        (bivariateGammaZeroPDF α₁ α₂) (θ.2 / θ.1)) ∩ (Ioi 0 ∩ Ioo a b)))
private lemma bivariateScale_gamma_compl_lt_one {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {θ : ℝ × ℝ} (hθ : 0 < θ.1 ∧ 0 < θ.2) {S : Set ℝ} (hSm : MeasurableSet S) {b : ℝ}
    (hb : 0 < b) (hdisj : ∀ t ∈ Ioo 0 b, t ∉ S) :
    (bivariateScaleMeasure (bivariateGammaZeroPDF α₁ α₂) θ).real {p | p.2 / p.1 ∈ S} < 1 := by
  have _ := isProbabilityMeasure_bivariateScaleMeasure
    (isBivariatePosDensity_bivariateGammaZeroPDF hα₁ hα₂) hθ
  have hle := measureReal_mono (μ := bivariateScaleMeasure (bivariateGammaZeroPDF α₁ α₂) θ)
    (show {p : ℝ × ℝ | p.2 / p.1 ∈ Ioo 0 b} ⊆ {p : ℝ × ℝ | p.2 / p.1 ∈ S}ᶜ from fun _ ↦ hdisj _)
  rw [probReal_compl_eq_one_sub (s := {p : ℝ × ℝ | p.2 / p.1 ∈ S})
    (hSm.preimage (measurable_snd.div measurable_fst))] at hle
  linarith [bivariateScale_bivariateGammaZeroPDF_ratio_Ioo_pos hα₁ hα₂ hθ le_rfl hb]
private lemma gamma_ratio_pos {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) {θ : ℝ × ℝ}
    (hθ : θ ∈ orderedScaleSet) {b : ℝ} (hb : 0 < b) {S : Set (ℝ × ℝ)}
    (hsub : {p : ℝ × ℝ | p.2 / p.1 ∈ Ioo 0 b} ⊆ S) :
    0 < (bivariateScaleMeasure (bivariateGammaZeroPDF α₁ α₂) θ).real S :=
  let hθ' := mem_orderedScaleSet_iff.1 hθ
  let _ := isProbabilityMeasure_bivariateScaleMeasure
    (isBivariatePosDensity_bivariateGammaZeroPDF hα₁ hα₂) ⟨hθ'.1, hθ'.1.trans_le hθ'.2⟩
  (bivariateScale_bivariateGammaZeroPDF_ratio_Ioo_pos hα₁ hα₂
    ⟨hθ'.1, hθ'.1.trans_le hθ'.2⟩ le_rfl hb).trans_le (measureReal_mono hsub)
private lemma gamma_nearer_congr {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {L : ℝ × ℝ → ℝ → ℝ} {δ₁ δ₁' δ₂ δ₂' : ℝ × ℝ → ℝ}
    (h1 : ∀ p : ℝ × ℝ, 0 < p.1 → 0 < p.2 → δ₁ p = δ₁' p)
    (h2 : ∀ p : ℝ × ℝ, 0 < p.1 → 0 < p.2 → δ₂ p = δ₂' p)
    (hdom : IsGenPitmanNearerEverywhere (bivariateScaleMeasure (bivariateGammaZeroPDF α₁ α₂))
      L orderedScaleSet δ₁' δ₂') : IsGenPitmanNearerEverywhere
      (bivariateScaleMeasure (bivariateGammaZeroPDF α₁ α₂)) L orderedScaleSet δ₁ δ₂ := by
  rw [isGenPitmanNearerEverywhere_iff] at hdom ⊢; intro θ hθ
  have hθ' := mem_orderedScaleSet_iff.1 hθ
  have hm (r : ℝ → ℝ → Prop) : {p | r (L θ (δ₁ p)) (L θ (δ₂ p))} =ᵐ[bivariateScaleMeasure
      (bivariateGammaZeroPDF α₁ α₂) θ] {p | r (L θ (δ₁' p)) (L θ (δ₂' p))} :=
    (ae_mem_pos_quadrant_bivariateScaleMeasure (isBivariatePosDensity_bivariateGammaZeroPDF hα₁ hα₂)
      ⟨hθ'.1, hθ'.1.trans_le hθ'.2⟩).mono fun p hp ↦ by simp [h1 p hp.1 hp.2, h2 p hp.1 hp.2]
  rw [genPitmanNearness_def, measureReal_congr (hm (· < ·)), measureReal_congr (hm (· = ·)),
    ← genPitmanNearness_def]; exact hdom θ hθ
private lemma gamma_pnsee_isGenPitmanNearest {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (b : Bool) {W : ℝ → ℝ} (hW : IsGeneralScaleLoss W) (hWc : ContinuousAt W 1) :
    IsGenPitmanNearest (bivariateScaleMeasure (bivariateGammaZeroPDF α₁ α₂))
      (fun θ a ↦ W (a / cond b θ.2 θ.1)) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))
      {fun p : ℝ × ℝ ↦ c * cond b p.2 p.1 | c > 0}
      (fun p : ℝ × ℝ ↦ cond b p.2 p.1 / gammaMedian (cond b α₂ α₁)) := by
  have hα : 0 < cond b α₂ α₁ := by cases b <;> assumption
  have _ := isProbabilityMeasure_gammaMeasure hα one_pos
  have _ := isProbabilityMeasure_gammaMeasure hα₁ one_pos
  have _ := isProbabilityMeasure_gammaMeasure hα₂ one_pos
  have hIic : (gammaMeasure (cond b α₂ α₁) 1) (Iic 0) = 0 := measure_mono_null
    (fun _ hx ↦ not_lt.2 (mem_Iic.1 hx)) (ae_iff.1 (ae_pos_gammaMeasure _ 1))
  have h1d := (isGenPitmanNearest_iff ..).1 (pnsee_isGenPitmanNearest_const hIic
    (hasStrictMedianNeighborhood_gammaMeasure hα one_pos) hW hWc)
  rw [← gammaMedian_def] at h1d
  have hpre {θ : ℝ × ℝ} (hθ : 0 < θ.1 ∧ 0 < θ.2) (S : Set ℝ) : bivariateScaleMeasure
      (bivariateGammaZeroPDF α₁ α₂) θ {p | cond b p.2 p.1 ∈ S} = ((gammaMeasure
      (cond b α₂ α₁) 1).map (fun z ↦ cond b θ.2 θ.1 * z)) S := by
    let e₁ : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ θ.1 hθ.1.ne').toMeasurableEquiv
    let e₂ : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ θ.2 hθ.2.ne').toMeasurableEquiv
    let E := e₁.prodCongr e₂
    rw [bivariateScaleMeasure_bivariateGammaZeroPDF_eq_map hα₁ hθ,
      show (fun z : ℝ × ℝ ↦ (θ.1 * z.1, θ.2 * z.2)) = E from rfl, E.map_apply]
    cases b <;> dsimp only [Bool.cond_false, Bool.cond_true]
    · rw [show E ⁻¹' {p : ℝ × ℝ | p.1 ∈ S} = (e₁ ⁻¹' S) ×ˢ univ from Set.ext fun ⟨_, _⟩ ↦
          by simp only [mem_preimage, mem_prod, mem_univ, and_true, mem_ofPred_eq]; rfl,
        Measure.prod_prod, measure_univ, mul_one]; exact (e₁.map_apply S).symm
    · rw [show E ⁻¹' {p : ℝ × ℝ | p.2 ∈ S} = univ ×ˢ (e₂ ⁻¹' S) from Set.ext fun ⟨_, _⟩ ↦
          by simp only [mem_preimage, mem_prod, mem_univ, true_and, mem_ofPred_eq]; rfl,
        Measure.prod_prod, measure_univ, one_mul]; exact (e₂.map_apply S).symm
  let m := gammaMedian (cond b α₂ α₁)
  have hEq : (fun p : ℝ × ℝ ↦ cond b p.2 p.1 / m) = fun p ↦ m⁻¹ * cond b p.2 p.1 :=
    funext fun _ ↦ by ring
  rw [isGenPitmanNearest_iff]; refine ⟨⟨m⁻¹, inv_pos.2 (gammaMedian_pos hα), hEq.symm⟩, ?_⟩
  rintro _ ⟨c, hc, rfl⟩; have h1c := h1d.2 (fun y ↦ c * y) ⟨c, hc, rfl⟩
  have hgpn {θ : ℝ × ℝ} (hθ : θ ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) : genPitmanNearness
      (bivariateScaleMeasure (bivariateGammaZeroPDF α₁ α₂)) (fun θ a ↦ W (a / cond b θ.2 θ.1))
      (fun p ↦ cond b p.2 p.1 / m) (fun p ↦ c * cond b p.2 p.1) θ = genPitmanNearness
      (fun t ↦ (gammaMeasure (cond b α₂ α₁) 1).map (fun z ↦ t * z)) (fun t a ↦ W (a / t))
      (fun y ↦ m⁻¹ * y) (fun y ↦ c * y) (cond b θ.2 θ.1) := by
    rw [hEq, genPitmanNearness_def, genPitmanNearness_def]; simp only [measureReal_def]
    erw [hpre hθ {y | W (m⁻¹ * y / cond b θ.2 θ.1) < W (c * y / cond b θ.2 θ.1)},
      hpre hθ {y | W (m⁻¹ * y / cond b θ.2 θ.1) = W (c * y / cond b θ.2 θ.1)}]
  refine ⟨fun _ hθ ↦ (hgpn hθ).symm ▸ h1c.1 _ (by cases b <;> [exact hθ.1; exact hθ.2]),
    fun ⟨θ, hθ, hne⟩ ↦ ?_⟩
  rw [show {x : ℝ × ℝ | cond b x.2 x.1 / m ≠ (fun p ↦ c * cond b p.2 p.1) x} = {p | cond b p.2 p.1 ∈
      {y | m⁻¹ * y ≠ c * y}} by ext; simp [div_eq_mul_inv, mul_comm], hpre hθ] at hne
  obtain ⟨t, ht, hgt⟩ := h1c.2 ⟨cond b θ.2 θ.1, by cases b <;> [exact hθ.1; exact hθ.2], hne⟩
  cases b <;> [exact ⟨(t, 1), ⟨ht, zero_lt_one⟩, by rwa [hgpn ⟨ht, zero_lt_one⟩]⟩;
    exact ⟨(1, t), ⟨zero_lt_one, ht⟩, by rwa [hgpn ⟨zero_lt_one, ht⟩]⟩]
end GammaDensityAndMedians

section Example4_1_1
/-- Restricted MLE `δ_{1,RMLE}(X) = min (X₁ / α₁) ((X₁ + X₂) / (α₁ + α₂))` for `θ₁`. -/
def gammaEst1RMLE (α₁ α₂ : ℝ) (p : ℝ × ℝ) : ℝ := min (p.1 / α₁) ((p.1 + p.2) / (α₁ + α₂))
/-- Function-level unfolding lemma for `gammaEst1RMLE`. -/
theorem gammaEst1RMLE_def (α₁ α₂ : ℝ) : gammaEst1RMLE α₁ α₂ =
    fun p ↦ min (p.1 / α₁) ((p.1 + p.2) / (α₁ + α₂)) := by rfl
/-- Pointwise unfolding lemma for `gammaEst1RMLE`. -/
@[simp] theorem gammaEst1RMLE_apply (α₁ α₂ : ℝ) (p : ℝ × ℝ) : gammaEst1RMLE α₁ α₂ p =
    min (p.1 / α₁) ((p.1 + p.2) / (α₁ + α₂)) := by rfl
/-- Improved shrinkage estimator `δ_{1,RMLE}^*(X)` dominating `gammaEst1RMLE` under `θ₁ ≤ θ₂`. -/
def gammaEst1RMLEStar (α₁ α₂ : ℝ) (p : ℝ × ℝ) : ℝ :=
  max (p.1 / gammaMedian (α₁ + α₂)) (min (p.1 / α₁) ((p.1 + p.2) / (α₁ + α₂)))
/-- Function-level unfolding lemma for `gammaEst1RMLEStar`. -/
theorem gammaEst1RMLEStar_def (α₁ α₂ : ℝ) : gammaEst1RMLEStar α₁ α₂ = fun p ↦
    max (p.1 / gammaMedian (α₁ + α₂)) (min (p.1 / α₁) ((p.1 + p.2) / (α₁ + α₂))) := by rfl
/-- Pointwise unfolding lemma for `gammaEst1RMLEStar`. -/
@[simp] theorem gammaEst1RMLEStar_apply (α₁ α₂ : ℝ) (p : ℝ × ℝ) : gammaEst1RMLEStar α₁ α₂ p =
    max (p.1 / gammaMedian (α₁ + α₂)) (min (p.1 / α₁) ((p.1 + p.2) / (α₁ + α₂))) := by rfl
/-- Unrestricted Pitman-nearest scale equivariant estimator `δ_{1,PNSEE}(X) = X₁ / ν(α₁)`. -/
def gammaEst1PNSEE (α₁ : ℝ) (p : ℝ × ℝ) : ℝ := p.1 / gammaMedian α₁
/-- Function-level unfolding lemma for `gammaEst1PNSEE`. -/
theorem gammaEst1PNSEE_def (α₁ : ℝ) : gammaEst1PNSEE α₁ = fun p ↦ p.1 / gammaMedian α₁ := by rfl
/-- Pointwise unfolding lemma for `gammaEst1PNSEE`. -/
@[simp] theorem gammaEst1PNSEE_apply (α₁ : ℝ) (p : ℝ × ℝ) : gammaEst1PNSEE α₁ p =
    p.1 / gammaMedian α₁ := by rfl
/-- Improved shrinkage estimator `δ_{1,PNSEE}^*(X)` dominating `gammaEst1PNSEE` under `θ₁ ≤ θ₂`. -/
def gammaEst1PNSEEStar (α₁ α₂ : ℝ) (p : ℝ × ℝ) : ℝ := max (p.1 / gammaMedian (α₁ + α₂))
  (min (p.1 / gammaMedian α₁) ((p.1 + p.2) / gammaMedian (α₁ + α₂)))
/-- Function-level unfolding lemma for `gammaEst1PNSEEStar`. -/
theorem gammaEst1PNSEEStar_def (α₁ α₂ : ℝ) : gammaEst1PNSEEStar α₁ α₂ = fun p ↦
    max (p.1 / gammaMedian (α₁ + α₂)) (min (p.1 / gammaMedian α₁)
      ((p.1 + p.2) / gammaMedian (α₁ + α₂))) := by rfl
/-- Pointwise unfolding lemma for `gammaEst1PNSEEStar`. -/
@[simp] theorem gammaEst1PNSEEStar_apply (α₁ α₂ : ℝ) (p : ℝ × ℝ) : gammaEst1PNSEEStar α₁ α₂ p =
    max (p.1 / gammaMedian (α₁ + α₂)) (min (p.1 / gammaMedian α₁)
      ((p.1 + p.2) / gammaMedian (α₁ + α₂))) := by rfl
/-- Unrestricted unbiased estimator `δ_{1,UE}(X) = X₁ / α₁` for `θ₁`. -/
def gammaEst1UE (α₁ : ℝ) (p : ℝ × ℝ) : ℝ := p.1 / α₁
/-- Function-level unfolding lemma for `gammaEst1UE`. -/
theorem gammaEst1UE_def (α₁ : ℝ) : gammaEst1UE α₁ = fun p ↦ p.1 / α₁ := by rfl
/-- Pointwise unfolding lemma for `gammaEst1UE`. -/
@[simp] theorem gammaEst1UE_apply (α₁ : ℝ) (p : ℝ × ℝ) : gammaEst1UE α₁ p = p.1 / α₁ := by rfl
/-- Improved shrinkage estimator `δ_{1,UE}^*(X)` for `θ₁` under `θ₁ ≤ θ₂`. -/
def gammaEst1UEStar (α₁ α₂ : ℝ) (p : ℝ × ℝ) : ℝ :=
  max (p.1 / gammaMedian (α₁ + α₂)) (min (p.1 / α₁) ((p.1 + p.2) / gammaMedian (α₁ + α₂)))
/-- Function-level unfolding lemma for `gammaEst1UEStar`. -/
theorem gammaEst1UEStar_def (α₁ α₂ : ℝ) : gammaEst1UEStar α₁ α₂ = fun p ↦
    max (p.1 / gammaMedian (α₁ + α₂)) (min (p.1 / α₁) ((p.1 + p.2) / gammaMedian (α₁ + α₂))) :=
  by rfl
/-- Pointwise unfolding lemma for `gammaEst1UEStar`. -/
@[simp] theorem gammaEst1UEStar_apply (α₁ α₂ : ℝ) (p : ℝ × ℝ) : gammaEst1UEStar α₁ α₂ p =
    max (p.1 / gammaMedian (α₁ + α₂)) (min (p.1 / α₁) ((p.1 + p.2) / gammaMedian (α₁ + α₂))) :=
  by rfl
/-- By the Chen–Rubin lower bound, `1 / 3 ≤ α₂` guarantees `α₁ < gammaMedian (α₁ + α₂)`. -/
theorem lt_gammaMedian_add_of_one_third_le {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 1 / 3 ≤ α₂) :
    α₁ < gammaMedian (α₁ + α₂) :=
  (show α₁ ≤ α₁ + α₂ - 1 / 3 by linarith).trans_lt (sub_one_third_lt_gammaMedian (by linarith))
private lemma ratio_mul_le_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {p : ℝ × ℝ} (hp₁ : 0 < p.1) :
    p.2 / p.1 ≤ a / b - 1 ↔ (p.1 + p.2) / a ≤ p.1 / b := by
  rw [div_le_iff₀ hp₁, sub_mul, one_mul, le_sub_iff_add_le, div_mul_eq_mul_div, le_div_iff₀ hb,
    div_le_div_iff₀ ha hb, add_comm p.2 p.1, mul_comm a p.1]
private lemma ratio_lt_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {p : ℝ × ℝ} (hp₁ : 0 < p.1) :
    p.2 / p.1 < a / b - 1 ↔ (p.1 + p.2) / a < p.1 / b := by
  rw [div_lt_iff₀ hp₁, sub_mul, one_mul, lt_sub_iff_add_lt, div_mul_eq_mul_div, lt_div_iff₀ hb,
    div_lt_div_iff₀ ha hb, add_comm p.2 p.1, mul_comm a p.1]
private lemma one_add_div_mul_fst {p : ℝ × ℝ} {c : ℝ} (hp₁ : 0 < p.1) :
    (1 + p.2 / p.1) / c * p.1 = (p.1 + p.2) / c := by field_simp [hp₁.ne']
private lemma one_add_div_mul_snd {p : ℝ × ℝ} {c : ℝ} (hp₁ : 0 < p.1) (hp₂ : 0 < p.2) :
    (1 + p.2 / p.1) / (p.2 / p.1 * c) * p.2 = (p.1 + p.2) / c := by
  field_simp [hp₁.ne', hp₂.ne']
/-- Three-branch piecewise form of `gammaEst1RMLEStar` when `α₁ ≤ gammaMedian (α₁ + α₂)`. -/
theorem gammaEst1RMLEStar_piecewise_of_le {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hle : α₁ ≤ gammaMedian (α₁ + α₂)) {p : ℝ × ℝ} (hp₁ : 0 < p.1) : gammaEst1RMLEStar α₁ α₂ p =
      if p.2 / p.1 ≤ (α₁ + α₂) / gammaMedian (α₁ + α₂) - 1 then p.1 / gammaMedian (α₁ + α₂)
      else if p.2 / p.1 ≤ α₂ / α₁ then (p.1 + p.2) / (α₁ + α₂) else p.1 / α₁ := by
  have hα₁₂ := add_pos hα₁ hα₂; have hν := gammaMedian_pos hα₁₂
  have h1 := div_le_div_of_nonneg_left hp₁.le hα₁ hle
  have hcut : α₂ / α₁ = (α₁ + α₂) / α₁ - 1 := by field_simp [hα₁.ne']; ring
  rw [gammaEst1RMLEStar_apply]; split_ifs with hb1 hb2
  · let c := (ratio_mul_le_iff hα₁₂ hν hp₁).1 hb1; rw [min_eq_right (c.trans h1), max_eq_left c]
  · rw [min_eq_right ((ratio_mul_le_iff hα₁₂ hα₁ hp₁).1 (hcut ▸ hb2)),
      max_eq_right (not_le.1 ((ratio_mul_le_iff hα₁₂ hν hp₁).not.1 hb1)).le]
  · rw [min_eq_left (not_le.1 ((ratio_mul_le_iff hα₁₂ hα₁ hp₁).not.1 (hcut ▸ hb2))).le,
      max_eq_right h1]
/-- Single-branch collapse of `gammaEst1RMLEStar` when `gammaMedian (α₁ + α₂) < α₁`. -/
theorem gammaEst1RMLEStar_of_lt {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hlt : gammaMedian (α₁ + α₂) < α₁) {p : ℝ × ℝ} (hp₁ : 0 ≤ p.1) :
    gammaEst1RMLEStar α₁ α₂ p = p.1 / gammaMedian (α₁ + α₂) := by
  rw [gammaEst1RMLEStar_apply, max_eq_left ((min_le_left _ _).trans
    (div_le_div_of_nonneg_left hp₁ (gammaMedian_pos (add_pos hα₁ hα₂)) hlt.le))]
/-- Two-branch piecewise form of `gammaEst1PNSEEStar` on `0 < p.1, 0 ≤ p.2`. -/
theorem gammaEst1PNSEEStar_piecewise {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) {p : ℝ × ℝ}
    (hp₁ : 0 < p.1) (hp₂ : 0 ≤ p.2) : gammaEst1PNSEEStar α₁ α₂ p = if p.2 / p.1 ≤
      gammaMedian (α₁ + α₂) / gammaMedian α₁ - 1 then (p.1 + p.2) / gammaMedian (α₁ + α₂) else
      p.1 / gammaMedian α₁ := by
  have hν₁ := gammaMedian_pos hα₁; have hν₁₂ := gammaMedian_pos (add_pos hα₁ hα₂)
  rw [gammaEst1PNSEEStar_apply]; split_ifs with hb
  · rw [min_eq_right ((ratio_mul_le_iff hν₁₂ hν₁ hp₁).1 hb),
      max_eq_right (div_le_div_of_nonneg_right (by linarith) hν₁₂.le)]
  · rw [min_eq_left (not_le.1 ((ratio_mul_le_iff hν₁₂ hν₁ hp₁).not.1 hb)).le, max_eq_right
      (div_le_div_of_nonneg_left hp₁.le hν₁ (gammaMedian_lt_gammaMedian_add hα₁ hα₂).le)]
/-- Two-branch piecewise form of `gammaEst1UEStar` when `α₁ ≤ gammaMedian (α₁ + α₂)`. -/
theorem gammaEst1UEStar_piecewise_of_le {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hle : α₁ ≤ gammaMedian (α₁ + α₂)) {p : ℝ × ℝ} (hp₁ : 0 < p.1) (hp₂ : 0 ≤ p.2) :
    gammaEst1UEStar α₁ α₂ p = if p.2 / p.1 < gammaMedian (α₁ + α₂) / α₁ - 1 then
      (p.1 + p.2) / gammaMedian (α₁ + α₂) else p.1 / α₁ := by
  have hν₁₂ := gammaMedian_pos (add_pos hα₁ hα₂)
  rw [gammaEst1UEStar_apply]; split_ifs with hb
  · rw [min_eq_right ((ratio_lt_iff hν₁₂ hα₁ hp₁).1 hb).le,
      max_eq_right (div_le_div_of_nonneg_right (by linarith) hν₁₂.le)]
  · rw [min_eq_left (not_lt.1 ((ratio_lt_iff hν₁₂ hα₁ hp₁).not.1 hb)),
      max_eq_right (div_le_div_of_nonneg_left hp₁.le hα₁ hle)]
/-- Single-branch collapse of `gammaEst1UEStar` when `gammaMedian (α₁ + α₂) < α₁`. -/
theorem gammaEst1UEStar_of_lt {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hlt : gammaMedian (α₁ + α₂) < α₁) {p : ℝ × ℝ} (hp₁ : 0 ≤ p.1) :
    gammaEst1UEStar α₁ α₂ p = p.1 / gammaMedian (α₁ + α₂) := by
  rw [gammaEst1UEStar_apply, max_eq_left ((min_le_left _ _).trans
    (div_le_div_of_nonneg_left hp₁ (gammaMedian_pos (add_pos hα₁ hα₂)) hlt.le))]
/-- Degeneracy at `gammaMedian (α₁ + α₂) = α₁` (Erratum #4): `gammaEst1UEStar = gammaEst1UE`. -/
theorem gammaEst1UEStar_eq_ue_of_eq {α₁ α₂ : ℝ} (heq : gammaMedian (α₁ + α₂) = α₁) :
    gammaEst1UEStar α₁ α₂ = gammaEst1UE α₁ := by
  ext p; rw [gammaEst1UEStar_apply, heq, gammaEst1UE_apply, max_eq_left (min_le_left _ _)]
/-- Unrestricted `PNSEE` optimality of `gammaEst1PNSEE α₁` for `θ₁` in the gamma model. -/
theorem gammaEst1PNSEE_isGenPitmanNearest {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {W : ℝ → ℝ} (hW : IsGeneralScaleLoss W) (hWc : ContinuousAt W 1) :
    IsGenPitmanNearest (bivariateScaleMeasure (bivariateGammaZeroPDF α₁ α₂))
      (fun θ a ↦ W (a / θ.1)) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))
      {fun p : ℝ × ℝ ↦ c * p.1 | c > 0} (gammaEst1PNSEE α₁) :=
  gamma_pnsee_isGenPitmanNearest hα₁ hα₂ false hW hWc
private lemma gamma_first_bounds {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    ∀ lam ≥ 1, ∀ t > 0, 0 < scaleDiffPDF (bivariateGammaZeroPDF α₁ α₂) lam t →
      gammaMedian (α₁ + α₂) / (1 + t) ≤ scaleCondMedian1 (bivariateGammaZeroPDF α₁ α₂) lam t ∧
        scaleCondMedian1 (bivariateGammaZeroPDF α₁ α₂) lam t ≤ gammaMedian (α₁ + α₂) :=
  fun lam hlam t ht _ ↦ let hν := gammaMedian_pos (add_pos hα₁ hα₂)
  (scaleCondMedian1_bivariateGammaZeroPDF_eq hα₁ hα₂ (zero_lt_one.trans_le hlam) ht).symm ▸
    ⟨div_le_div_of_nonneg_left hν.le (by positivity) (by linarith [div_le_self ht.le hlam]),
      div_le_self hν.le (le_add_of_nonneg_right (div_nonneg ht.le (by linarith)))⟩
private lemma gamma_first_shrinkage_aux {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {W ψ : ℝ → ℝ} (hW : IsGeneralScaleLoss W) (hWc : ContinuousAt W 1) (hψp : ∀ t > 0, 0 < ψ t)
    (hψ : Measurable ψ) {b : ℝ} (hb : 0 < b) (hdisj : ∀ t ∈ Ioo 0 b,
      ¬(1 / gammaMedian (α₁ + α₂) ≤ ψ t ∧ ψ t ≤ (1 + t) / gammaMedian (α₁ + α₂))) :
    IsGenPitmanNearerEverywhere (bivariateScaleMeasure (bivariateGammaZeroPDF α₁ α₂))
      (fun θ a ↦ W (a / θ.1)) orderedScaleSet (fun p ↦ max (p.1 / gammaMedian (α₁ + α₂))
        (min (ψ (p.2 / p.1) * p.1) ((p.1 + p.2) / gammaMedian (α₁ + α₂))))
      (fun p ↦ ψ (p.2 / p.1) * p.1) := by
  let l : ℝ → ℝ := fun t ↦ gammaMedian (α₁ + α₂) / (1 + t)
  have hl_m : Measurable l := measurable_const.div (measurable_const.add measurable_id)
  have hbnd := gamma_first_bounds hα₁ hα₂
  refine gamma_nearer_congr hα₁ hα₂ (fun p hp₁ _ ↦ by
    rw [max_mul_of_nonneg _ _ hp₁.le, min_mul_of_nonneg _ _ hp₁.le, one_div_mul_eq_div]
    simp only [one_div_div, one_add_div_mul_fst hp₁]) (fun _ _ _ ↦ rfl) (scale_first_shrinkage
    (isBivariatePosDensity_bivariateGammaZeroPDF hα₁ hα₂) hW hWc (fun _ hl _ ht _ ↦
      hasStrictMedianNeighborhood_scaleCondMeasure1_bivariateGammaZeroPDF hα₁ hα₂
        (zero_lt_one.trans_le hl) ht) hψp (fun _ _ ↦ div_pos (gammaMedian_pos (add_pos hα₁ hα₂))
      (by positivity)) hψ hl_m measurable_const
    (fun _ hl _ ht d ↦ (hbnd _ hl _ ht d).1) (fun _ hl _ ht d ↦ (hbnd _ hl _ ht d).2)
    fun _ hθ ↦ let h := mem_orderedScaleSet_iff.1 hθ; bivariateScale_gamma_compl_lt_one hα₁ hα₂
      ⟨h.1, h.1.trans_le h.2⟩ ((measurableSet_le measurable_const hψ).inter (measurableSet_le hψ
        (measurable_const.div hl_m))) hb fun t ht ⟨h1, h2⟩ ↦ hdisj t ht ⟨h1, by simpa [l] using h2⟩)
private lemma gamma_first_shrinkage_const {α₁ α₂ c : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hc : 0 < c) (hne : gammaMedian (α₁ + α₂) ≠ c) {W : ℝ → ℝ} (hW : IsGeneralScaleLoss W)
    (hWc : ContinuousAt W 1) : IsGenPitmanNearerEverywhere (bivariateScaleMeasure
      (bivariateGammaZeroPDF α₁ α₂)) (fun θ a ↦ W (a / θ.1)) orderedScaleSet (fun p ↦ max
        (p.1 / gammaMedian (α₁ + α₂)) (min (p.1 / c) ((p.1 + p.2) / gammaMedian (α₁ + α₂))))
      (fun p ↦ p.1 / c) := by
  have hν₁₂ := gammaMedian_pos (add_pos hα₁ hα₂)
  have haux {b} (hb : 0 < b) (hdisj : ∀ t ∈ Ioo 0 b, ¬(1 / gammaMedian (α₁ + α₂) ≤ 1 / c ∧
      1 / c ≤ (1 + t) / gammaMedian (α₁ + α₂))) := gamma_first_shrinkage_aux hα₁ hα₂ hW hWc
    (ψ := fun _ ↦ 1 / c) (fun _ _ ↦ one_div_pos.2 hc) measurable_const hb hdisj
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simpa only [one_div_mul_eq_div] using haux zero_lt_one fun _ _ ⟨hge, _⟩ ↦
      (one_div_lt_one_div_of_lt hν₁₂ hlt).not_ge hge
  · simpa only [one_div_mul_eq_div] using haux (by rw [sub_pos, one_lt_div hc]; exact hgt)
      fun t ht ⟨_, hle⟩ ↦ ((ratio_lt_iff hν₁₂ hc (p := (1, t)) zero_lt_one).1
        (by simpa using ht.2)).not_ge hle
/-- **Example 4.1.1 (i)**: `gammaEst1RMLEStar α₁ α₂` dominates `gammaEst1RMLE α₁ α₂`. -/
theorem gammaEst1RMLEStar_nearer_rmle {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {W : ℝ → ℝ} (hW : IsGeneralScaleLoss W) (hWc : ContinuousAt W 1) :
    IsGenPitmanNearerEverywhere (bivariateScaleMeasure (bivariateGammaZeroPDF α₁ α₂))
      (fun θ a ↦ W (a / θ.1)) orderedScaleSet (gammaEst1RMLEStar α₁ α₂) (gammaEst1RMLE α₁ α₂) := by
  have hα₁₂ := add_pos hα₁ hα₂; have hν := gammaMedian_pos hα₁₂
  have hν_lt := gammaMedian_lt_self hα₁₂
  refine gamma_nearer_congr hα₁ hα₂ (fun p hp₁ hp₂ ↦ by rw [gammaEst1RMLEStar_apply,
      min_mul_of_nonneg _ _ hp₁.le, one_div_mul_eq_div, one_add_div_mul_fst hp₁, min_eq_left
        ((min_le_right _ _).trans (div_le_div_of_nonneg_left (add_pos hp₁ hp₂).le hν hν_lt.le))])
    (fun p hp₁ _ ↦ by rw [gammaEst1RMLE_apply, min_mul_of_nonneg _ _ hp₁.le, one_div_mul_eq_div,
      one_add_div_mul_fst hp₁]) (gamma_first_shrinkage_aux hα₁ hα₂ hW hWc (ψ := fun t ↦ min
      (1 / α₁) ((1 + t) / (α₁ + α₂))) (fun t ht ↦ lt_min (one_div_pos.2 hα₁) (div_pos (by
      linarith) hα₁₂)) (measurable_const.min ((measurable_const.add measurable_id).div_const _))
      (by rw [sub_pos, one_lt_div hν]; exact hν_lt) fun t ht ⟨hge, _⟩ ↦ ((ratio_lt_iff hα₁₂ hν
      (p := (1, t)) zero_lt_one).1 (by simpa using ht.2)).not_ge (hge.trans (min_le_right _ _)))
/-- **Example 4.1.1 (ii)**: `gammaEst1PNSEEStar α₁ α₂` dominates `gammaEst1PNSEE α₁`. -/
theorem gammaEst1PNSEEStar_nearer_pnsee {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {W : ℝ → ℝ} (hW : IsGeneralScaleLoss W) (hWc : ContinuousAt W 1) :
    IsGenPitmanNearerEverywhere (bivariateScaleMeasure (bivariateGammaZeroPDF α₁ α₂))
      (fun θ a ↦ W (a / θ.1)) orderedScaleSet (gammaEst1PNSEEStar α₁ α₂) (gammaEst1PNSEE α₁) :=
  gamma_first_shrinkage_const hα₁ hα₂ (gammaMedian_pos hα₁)
    (gammaMedian_lt_gammaMedian_add hα₁ hα₂).ne' hW hWc
/-- **Example 4.1.1 (iii)** (Erratum #4): `gammaEst1UEStar` dominates `gammaEst1UE` if `ν ≠ α₁`. -/
theorem gammaEst1UEStar_nearer_ue {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hne : gammaMedian (α₁ + α₂) ≠ α₁) {W : ℝ → ℝ} (hW : IsGeneralScaleLoss W)
    (hWc : ContinuousAt W 1) : IsGenPitmanNearerEverywhere (bivariateScaleMeasure
      (bivariateGammaZeroPDF α₁ α₂)) (fun θ a ↦ W (a / θ.1)) orderedScaleSet
      (gammaEst1UEStar α₁ α₂) (gammaEst1UE α₁) := gamma_first_shrinkage_const hα₁ hα₂ hα₁ hne hW hWc
/-- Sufficient condition `1 / 3 ≤ α₂` for Example 4.1.1 `(iii)`. -/
theorem gammaEst1UEStar_nearer_ue_of_one_third_le {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 1 / 3 ≤ α₂)
    {W : ℝ → ℝ} (hW : IsGeneralScaleLoss W) (hWc : ContinuousAt W 1) :
    IsGenPitmanNearerEverywhere (bivariateScaleMeasure (bivariateGammaZeroPDF α₁ α₂))
      (fun θ a ↦ W (a / θ.1)) orderedScaleSet (gammaEst1UEStar α₁ α₂) (gammaEst1UE α₁) :=
  gammaEst1UEStar_nearer_ue hα₁ (by linarith) (lt_gammaMedian_add_of_one_third_le hα₁ hα₂).ne' hW
    hWc
/-- Erratum #4 witness: at `gammaMedian (α₁ + α₂) = α₁`, `GPN(δ_{1,UE}^*, δ_{1,UE}; θ) = 1 / 2`. -/
theorem gammaEst1UEStar_gpn_eq_half_of_eq {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (heq : gammaMedian (α₁ + α₂) = α₁) (W : ℝ → ℝ) {θ : ℝ × ℝ} (hθ : 0 < θ.1 ∧ 0 < θ.2) :
    genPitmanNearness (bivariateScaleMeasure (bivariateGammaZeroPDF α₁ α₂))
      (fun θ a ↦ W (a / θ.1)) (gammaEst1UEStar α₁ α₂) (gammaEst1UE α₁) θ = 1 / 2 := by
  have _ := isProbabilityMeasure_bivariateScaleMeasure
    (isBivariatePosDensity_bivariateGammaZeroPDF hα₁ hα₂) hθ
  rw [gammaEst1UEStar_eq_ue_of_eq heq, genPitmanNearness_self]
/-- **Example 4.1.1 (iv)**: for `ν(α₁ + α₂) ≤ α₁`, `gammaEst1UE` dominates `gammaEst1RMLE`. -/
theorem gammaEst1UE_nearer_rmle {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hle : gammaMedian (α₁ + α₂) ≤ α₁) {W : ℝ → ℝ} (hW : IsGeneralScaleLoss W)
    (hWc : ContinuousAt W 1) : IsGenPitmanNearerEverywhere (bivariateScaleMeasure
      (bivariateGammaZeroPDF α₁ α₂)) (fun θ a ↦ W (a / θ.1)) orderedScaleSet (gammaEst1UE α₁)
      (gammaEst1RMLE α₁ α₂) := by
  have hα₁₂ := add_pos hα₁ hα₂; have hν := gammaMedian_pos hα₁₂
  have hlt (t : ℝ) : (1 + t) / (α₁ + α₂) < 1 / α₁ ↔ t < α₂ / α₁ := by
    rw [div_lt_div_iff₀ hα₁₂ hα₁, lt_div_iff₀ hα₁]; constructor <;> intro <;> linarith
  refine gamma_nearer_congr hα₁ hα₂ (fun _ _ _ ↦ by rw [gammaEst1UE_apply]; ring) (fun p hp₁ _ ↦
    by rw [gammaEst1RMLE_apply, min_mul_of_nonneg _ _ hp₁.le, one_div_mul_eq_div,
      one_add_div_mul_fst hp₁]) (scale_first_cor_of_between
    (isBivariatePosDensity_bivariateGammaZeroPDF hα₁ hα₂) hW hWc (l := fun t ↦ gammaMedian (α₁ +
      α₂) / (1 + t)) (u := fun _ ↦ (gammaMedian (α₁ + α₂) : EReal)) (ψ := fun t ↦ min (1 / α₁)
      ((1 + t) / (α₁ + α₂))) (fun _ hl _ ht _ ↦
      hasStrictMedianNeighborhood_scaleCondMeasure1_bivariateGammaZeroPDF hα₁ hα₂
        (zero_lt_one.trans_le hl) ht) (fun _ _ ↦ one_div_pos.2 hα₁) (fun t ht ↦ lt_min
      (one_div_pos.2 hα₁) (div_pos (by linarith) hα₁₂)) measurable_const (measurable_const.min
      ((measurable_const.add measurable_id).div_const _)) (fun _ hl _ ht d ↦
      (gamma_first_bounds hα₁ hα₂ _ hl _ ht d).1) (fun _ hl _ ht d ↦ EReal.coe_le_coe_iff.2
      (gamma_first_bounds hα₁ hα₂ _ hl _ ht d).2) (fun t _ ↦ (le_or_gt (α₂ / α₁) t).elim
      (fun hge ↦ .inl (min_eq_left (not_lt.1 ((hlt t).not.2 hge.not_gt))).symm) fun h ↦
      let h2 := (hlt t).2 h; .inr <| .inl <| by
        rw [min_eq_right h2.le, EReal.toReal_coe]
        exact ⟨EReal.coe_ne_top _, h2, one_div_le_one_div_of_le hν hle⟩) fun _ hθ ↦
      gamma_ratio_pos hα₁ hα₂ hθ (div_pos hα₂ hα₁) fun p hp ↦ show 1 / α₁ ≠ min _ _ from
        let h2 := (hlt (p.2 / p.1)).2 hp.2; (min_eq_right h2.le).symm ▸ h2.ne')
end Example4_1_1

section Example4_2_1
/-- Restricted MLE `δ_{2,RMLE}(X) = max (X₂ / α₂) ((X₁ + X₂) / (α₁ + α₂))` for `θ₂`. -/
def gammaEst2RMLE (α₁ α₂ : ℝ) (p : ℝ × ℝ) : ℝ := max (p.2 / α₂) ((p.1 + p.2) / (α₁ + α₂))
/-- Function-level unfolding lemma for `gammaEst2RMLE`. -/
theorem gammaEst2RMLE_def (α₁ α₂ : ℝ) : gammaEst2RMLE α₁ α₂ =
    fun p ↦ max (p.2 / α₂) ((p.1 + p.2) / (α₁ + α₂)) := by rfl
/-- Pointwise unfolding lemma for `gammaEst2RMLE`. -/
@[simp] theorem gammaEst2RMLE_apply (α₁ α₂ : ℝ) (p : ℝ × ℝ) : gammaEst2RMLE α₁ α₂ p =
    max (p.2 / α₂) ((p.1 + p.2) / (α₁ + α₂)) := by rfl
/-- Improved shrinkage estimator `δ_{2,RMLE}^*(X)` dominating `gammaEst2RMLE` under `θ₁ ≤ θ₂`. -/
def gammaEst2RMLEStar (α₁ α₂ : ℝ) (p : ℝ × ℝ) : ℝ :=
  max (p.2 / α₂) ((p.1 + p.2) / gammaMedian (α₁ + α₂))
/-- Function-level unfolding lemma for `gammaEst2RMLEStar`. -/
theorem gammaEst2RMLEStar_def (α₁ α₂ : ℝ) : gammaEst2RMLEStar α₁ α₂ =
    fun p ↦ max (p.2 / α₂) ((p.1 + p.2) / gammaMedian (α₁ + α₂)) := by rfl
/-- Pointwise unfolding lemma for `gammaEst2RMLEStar`. -/
@[simp] theorem gammaEst2RMLEStar_apply (α₁ α₂ : ℝ) (p : ℝ × ℝ) : gammaEst2RMLEStar α₁ α₂ p =
    max (p.2 / α₂) ((p.1 + p.2) / gammaMedian (α₁ + α₂)) := by rfl
/-- Unrestricted Pitman-nearest scale equivariant estimator `δ_{2,PNSEE}(X) = X₂ / ν(α₂)`. -/
def gammaEst2PNSEE (α₂ : ℝ) (p : ℝ × ℝ) : ℝ := p.2 / gammaMedian α₂
/-- Function-level unfolding lemma for `gammaEst2PNSEE`. -/
theorem gammaEst2PNSEE_def (α₂ : ℝ) : gammaEst2PNSEE α₂ = fun p ↦ p.2 / gammaMedian α₂ := by rfl
/-- Pointwise unfolding lemma for `gammaEst2PNSEE`. -/
@[simp] theorem gammaEst2PNSEE_apply (α₂ : ℝ) (p : ℝ × ℝ) : gammaEst2PNSEE α₂ p =
    p.2 / gammaMedian α₂ := by rfl
/-- Improved shrinkage estimator `δ_{2,PNSEE}^*(X)` dominating `gammaEst2PNSEE` under `θ₁ ≤ θ₂`. -/
def gammaEst2PNSEEStar (α₁ α₂ : ℝ) (p : ℝ × ℝ) : ℝ :=
  max (p.2 / gammaMedian α₂) ((p.1 + p.2) / gammaMedian (α₁ + α₂))
/-- Function-level unfolding lemma for `gammaEst2PNSEEStar`. -/
theorem gammaEst2PNSEEStar_def (α₁ α₂ : ℝ) : gammaEst2PNSEEStar α₁ α₂ =
    fun p ↦ max (p.2 / gammaMedian α₂) ((p.1 + p.2) / gammaMedian (α₁ + α₂)) := by rfl
/-- Pointwise unfolding lemma for `gammaEst2PNSEEStar`. -/
@[simp] theorem gammaEst2PNSEEStar_apply (α₁ α₂ : ℝ) (p : ℝ × ℝ) : gammaEst2PNSEEStar α₁ α₂ p =
    max (p.2 / gammaMedian α₂) ((p.1 + p.2) / gammaMedian (α₁ + α₂)) := by rfl
/-- Unrestricted unbiased estimator `δ_{2,UE}(X) = X₂ / α₂` for `θ₂`. -/
def gammaEst2UE (α₂ : ℝ) (p : ℝ × ℝ) : ℝ := p.2 / α₂
/-- Function-level unfolding lemma for `gammaEst2UE`. -/
theorem gammaEst2UE_def (α₂ : ℝ) : gammaEst2UE α₂ = fun p ↦ p.2 / α₂ := by rfl
/-- Pointwise unfolding lemma for `gammaEst2UE`. -/
@[simp] theorem gammaEst2UE_apply (α₂ : ℝ) (p : ℝ × ℝ) : gammaEst2UE α₂ p = p.2 / α₂ := by rfl
/-- Unrestricted `PNSEE` optimality of `gammaEst2PNSEE α₂` for `θ₂` in the gamma model. -/
theorem gammaEst2PNSEE_isGenPitmanNearest {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {W : ℝ → ℝ} (hW : IsGeneralScaleLoss W) (hWc : ContinuousAt W 1) :
    IsGenPitmanNearest (bivariateScaleMeasure (bivariateGammaZeroPDF α₁ α₂))
      (fun θ a ↦ W (a / θ.2)) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))
      {fun p : ℝ × ℝ ↦ c * p.2 | c > 0} (gammaEst2PNSEE α₂) :=
  gamma_pnsee_isGenPitmanNearest hα₁ hα₂ true hW hWc
private lemma gamma_second_upper {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    ∀ lam ≥ 1, ∀ t > 0, 0 < scaleDiffPDF (bivariateGammaZeroPDF α₁ α₂) lam t →
      scaleCondMedian2 (bivariateGammaZeroPDF α₁ α₂) lam t ≤
        (t / (1 + t)) * gammaMedian (α₁ + α₂) :=
  fun lam hlam t ht _ ↦
    (scaleCondMedian2_bivariateGammaZeroPDF_eq' hα₁ hα₂ (zero_lt_one.trans_le hlam) ht).symm ▸
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left ht.le (by positivity) (by linarith))
      (gammaMedian_pos (add_pos hα₁ hα₂)).le
private lemma gamma_second_inv_eq {ν t : ℝ} (hν : ν ≠ 0) (ht : 0 < t) :
    1 / (t / (1 + t) * ν) = (1 + t) / (t * ν) := by field_simp [ht.ne', hν]
private lemma gamma_second_shrinkage_aux {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {W ψ : ℝ → ℝ} (hW : IsGeneralScaleLoss W) (hWc : ContinuousAt W 1) (hψp : ∀ t > 0, 0 < ψ t)
    (hψ : Measurable ψ) {b : ℝ} (hb : 0 < b)
    (hlt : ∀ t ∈ Ioo 0 b, ψ t < (1 + t) / (t * gammaMedian (α₁ + α₂))) :
    IsGenPitmanNearerEverywhere (bivariateScaleMeasure (bivariateGammaZeroPDF α₁ α₂))
      (fun θ a ↦ W (a / θ.2)) orderedScaleSet
      (fun p ↦ max ((p.1 + p.2) / gammaMedian (α₁ + α₂)) (ψ (p.2 / p.1) * p.2))
      (fun p ↦ ψ (p.2 / p.1) * p.2) := by
  have hν := gammaMedian_pos (add_pos hα₁ hα₂)
  let u : ℝ → ℝ := fun t ↦ (t / (1 + t)) * gammaMedian (α₁ + α₂)
  have hu_m : Measurable u := (measurable_id.div (measurable_const.add measurable_id)).mul_const _
  refine gamma_nearer_congr hα₁ hα₂ (fun p hp₁ hp₂ ↦ by
    dsimp only [u]; rw [max_mul_of_nonneg _ _ hp₂.le, gamma_second_inv_eq hν.ne' (div_pos hp₂ hp₁),
      one_add_div_mul_snd hp₁ hp₂]) (fun _ _ _ ↦ rfl) (scale_second_shrinkage_upper
    (isBivariatePosDensity_bivariateGammaZeroPDF hα₁ hα₂) hW hWc (fun _ hl _ ht _ ↦
      hasStrictMedianNeighborhood_scaleCondMeasure2_bivariateGammaZeroPDF hα₁ hα₂
        (zero_lt_one.trans_le hl) ht) hψp hψ hu_m (gamma_second_upper hα₁ hα₂) fun _ hθ ↦
      let h := mem_orderedScaleSet_iff.1 hθ; bivariateScale_gamma_compl_lt_one hα₁ hα₂
        ⟨h.1, h.1.trans_le h.2⟩ (measurableSet_le (measurable_const.div hu_m) hψ) hb
        fun t ht hge ↦ (hlt t ht).not_ge (gamma_second_inv_eq hν.ne' ht.1 ▸ hge))
/-- **Example 4.2.1 (i)**: `gammaEst2RMLEStar α₁ α₂` dominates `gammaEst2RMLE α₁ α₂`. -/
theorem gammaEst2RMLEStar_nearer_rmle {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {W : ℝ → ℝ} (hW : IsGeneralScaleLoss W) (hWc : ContinuousAt W 1) :
    IsGenPitmanNearerEverywhere (bivariateScaleMeasure (bivariateGammaZeroPDF α₁ α₂))
      (fun θ a ↦ W (a / θ.2)) orderedScaleSet (gammaEst2RMLEStar α₁ α₂) (gammaEst2RMLE α₁ α₂) := by
  have hα₁₂ := add_pos hα₁ hα₂; have hν := gammaMedian_pos hα₁₂
  have hν_lt := gammaMedian_lt_self hα₁₂
  refine gamma_nearer_congr hα₁ hα₂ (fun p hp₁ hp₂ ↦ by rw [gammaEst2RMLEStar_apply,
      max_mul_of_nonneg _ _ hp₂.le, one_div_mul_eq_div, one_add_div_mul_snd hp₁ hp₂, max_comm
        ((p.1 + p.2) / gammaMedian (α₁ + α₂)), max_assoc, max_eq_right
        (div_le_div_of_nonneg_left (add_pos hp₁ hp₂).le hν hν_lt.le)]) (fun p hp₁ hp₂ ↦ by
      rw [gammaEst2RMLE_apply, max_mul_of_nonneg _ _ hp₂.le, one_div_mul_eq_div,
        one_add_div_mul_snd hp₁ hp₂]) (gamma_second_shrinkage_aux hα₁ hα₂ hW hWc (ψ := fun t ↦
      max (1 / α₂) ((1 + t) / (t * (α₁ + α₂)))) (fun _ _ ↦ lt_of_lt_of_le (one_div_pos.2 hα₂)
      (le_max_left _ _)) (measurable_const.max ((measurable_const.add measurable_id).div
      (measurable_id.mul_const _))) (div_pos hα₂ hν) fun t ht ↦ max_lt (by
      rw [div_lt_div_iff₀ hα₂ (mul_pos ht.1 hν)]
      nlinarith [mul_pos hα₂ ht.1, (lt_div_iff₀ hν).1 ht.2]) (div_lt_div_of_pos_left (by
      linarith [ht.1]) (mul_pos ht.1 hν) (mul_lt_mul_of_pos_left hν_lt ht.1)))
/-- **Example 4.2.1 (ii)**: `gammaEst2PNSEEStar α₁ α₂` dominates `gammaEst2PNSEE α₂`. -/
theorem gammaEst2PNSEEStar_nearer_pnsee {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {W : ℝ → ℝ} (hW : IsGeneralScaleLoss W) (hWc : ContinuousAt W 1) :
    IsGenPitmanNearerEverywhere (bivariateScaleMeasure (bivariateGammaZeroPDF α₁ α₂))
      (fun θ a ↦ W (a / θ.2)) orderedScaleSet (gammaEst2PNSEEStar α₁ α₂) (gammaEst2PNSEE α₂) := by
  have hν₂ := gammaMedian_pos hα₂; have hν₁₂ := gammaMedian_pos (add_pos hα₁ hα₂)
  refine gamma_nearer_congr hα₁ hα₂ (fun p _ _ ↦ by rw [gammaEst2PNSEEStar_apply, max_comm,
      one_div_mul_eq_div]) (fun p _ _ ↦ by rw [gammaEst2PNSEE_apply]; ring)
    (gamma_second_shrinkage_aux hα₁ hα₂ hW hWc (ψ := fun _ ↦ 1 / gammaMedian α₂) (fun _ _ ↦
      one_div_pos.2 hν₂) measurable_const (div_pos hν₂ hν₁₂) fun t ht ↦ by
      rw [div_lt_div_iff₀ hν₂ (mul_pos ht.1 hν₁₂)]
      nlinarith [mul_pos hν₂ ht.1, (lt_div_iff₀ hν₁₂).1 ht.2])
/-- **Example 4.2.1 (iii)**: `gammaEst2RMLE α₁ α₂` dominates `gammaEst2UE α₂`. -/
theorem gammaEst2RMLE_nearer_ue {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {W : ℝ → ℝ} (hW : IsGeneralScaleLoss W) (hWc : ContinuousAt W 1) :
    IsGenPitmanNearerEverywhere (bivariateScaleMeasure (bivariateGammaZeroPDF α₁ α₂))
      (fun θ a ↦ W (a / θ.2)) orderedScaleSet (gammaEst2RMLE α₁ α₂) (gammaEst2UE α₂) := by
  have hα₁₂ := add_pos hα₁ hα₂; have hν := gammaMedian_pos hα₁₂
  have hlt {t : ℝ} (ht : 0 < t) : 1 / α₂ < (1 + t) / (t * (α₁ + α₂)) ↔ t < α₂ / α₁ := by
    rw [div_lt_div_iff₀ hα₂ (mul_pos ht hα₁₂), lt_div_iff₀ hα₁]; constructor <;> intro <;> linarith
  refine gamma_nearer_congr hα₁ hα₂ (fun p hp₁ hp₂ ↦ by rw [gammaEst2RMLE_apply,
      max_mul_of_nonneg _ _ hp₂.le, one_div_mul_eq_div, one_add_div_mul_snd hp₁ hp₂])
    (fun _ _ _ ↦ by rw [gammaEst2UE_apply]; ring) (scale_second_cor_of_between
    (isBivariatePosDensity_bivariateGammaZeroPDF hα₁ hα₂) hW hWc (l := fun _ ↦ 0) (u := fun t ↦
      ((t / (1 + t) * gammaMedian (α₁ + α₂) : ℝ) : EReal)) (ξ := fun t ↦ max (1 / α₂)
      ((1 + t) / (t * (α₁ + α₂)))) (fun _ hl _ ht _ ↦
      hasStrictMedianNeighborhood_scaleCondMeasure2_bivariateGammaZeroPDF hα₁ hα₂
        (zero_lt_one.trans_le hl) ht) (fun _ _ ↦ lt_of_lt_of_le (one_div_pos.2 hα₂)
      (le_max_left _ _)) (fun _ _ ↦ one_div_pos.2 hα₂) (measurable_const.max
      ((measurable_const.add measurable_id).div (measurable_id.mul_const _))) measurable_const
    (fun _ hl _ ht _ ↦ (scaleCondMedian2_bivariateGammaZeroPDF_eq hα₁ hα₂ (zero_lt_one.trans_le hl)
      ht).symm ▸ (div_pos hν (by positivity)).le) (fun _ hl _ ht d ↦ EReal.coe_le_coe_iff.2
      (gamma_second_upper hα₁ hα₂ _ hl _ ht d)) (fun t ht ↦ (le_or_gt (α₂ / α₁) t).elim
      (fun hle ↦ .inl (max_eq_left (not_lt.1 ((hlt ht).not.2 hle.not_gt)))) fun h ↦
      let h1 := (hlt ht).2 h; .inr <| .inl <| by
        rw [EReal.toReal_coe, max_eq_right h1.le, gamma_second_inv_eq hν.ne' ht]
        exact ⟨EReal.coe_ne_top _, h1, div_le_div_of_nonneg_left (by linarith) (mul_pos ht hν)
          (mul_le_mul_of_nonneg_left (gammaMedian_lt_self hα₁₂).le ht.le)⟩) fun _ hθ ↦
      gamma_ratio_pos hα₁ hα₂ hθ (div_pos hα₂ hα₁) fun p hp ↦
        let h2 := (hlt hp.1).2 hp.2; show max _ _ ≠ _ from (max_eq_right h2.le).trans_ne h2.ne')
end Example4_2_1

end Papers.arxiv_2209_10803

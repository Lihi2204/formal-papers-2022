module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viswanathan Ramachandran, Gabriele Liga,
   Astrid Barreiro, Alex Alvarado, "Capacity Bounds for Optical WDM Channels with Peak Power
   Constraints", arXiv:2205.12193 (v1), https://arxiv.org/abs/2205.12193. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_12193.ChannelModel

import PaperLib.InformationTheory.Renyi.EntropyPower
import PaperLib.InformationTheory.Renyi.ShannonStamLieb
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Uniform Complex Disk Input, Output Convolution Density, and 2D Entropy Power Bound

This module develops the single-letter complex Gaussian channel analysis for uniform complex disk
inputs used in the achievability proof of `arXiv:2205.12193v1` (Section 2, ,
):

- **Uniform complex disk input**: Lebesgue density `diskPDF r`, Borel probability measure
  `diskMeasure r`, and scaling under nonzero complex gain multiplication (`map_mul_diskMeasure`).
- **AWGN output convolution density and 2D Shannon–Stam–Lieb EPI**: convolution density
  `awgnOutputPDF R_out σ`, positivity, boundedness, continuity, probability density property,
  logarithmic envelope (`abs_log_awgnOutputPDF_le`), and differential entropy lower bound
  `shannonDiffEntropy_awgnOutputPDF_ge`.
- **Single-letter information density expectation**: base-`2` information density
  `awgnInfoDensity`, output pushforward law (`map_awgnAdd_prod`), and expectation lower bound
  `integral_awgnInfoDensity_ge`.

## Main declarations

- `diskPDF`, `diskPDF_def`, `diskPDF_apply`, `isProbabilityDensity_diskPDF`, `diskMeasure`,
  `diskMeasure_def`, `isProbabilityMeasure_diskMeasure`, `map_mul_diskMeasure`.
- `awgnOutputPDF`, `awgnOutputPDF_def`, `ae_norm_le_diskMeasure`, `awgnOutputPDF_pos`,
  `awgnOutputPDF_le`, `continuous_awgnOutputPDF`, `isProbabilityDensity_awgnOutputPDF`,
  `abs_log_awgnOutputPDF_le`, `shannonDiffEntropy_awgnOutputPDF_ge`.
- `awgnInfoDensity`, `awgnInfoDensity_def`, `map_awgnAdd_prod`, `awgnOutRadius_pos`,
  `integral_awgnInfoDensity_ge`.
-/

public section
noncomputable section

namespace Papers.arxiv_2205_12193

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Convolution ENNReal NNReal Pointwise Topology

/-! ### Uniform Complex Disk Input and 2D Shannon–Stam–Lieb Entropy Power Inequality -/

section UniformDiskAndEPI

/-- Uniform Lebesgue density `(π * r ^ 2)⁻¹` on the closed complex disk `{z : ℂ | ‖z‖ ≤ r}`,
evaluating to `0` outside the closed disk (and identically `0` when `r ≤ 0`). -/
def diskPDF (r : ℝ) (z : ℂ) : ℝ :=
  if ‖z‖ ≤ r then (Real.pi * r ^ 2)⁻¹ else 0

theorem diskPDF_def (r : ℝ) (z : ℂ) :
    diskPDF r z = if ‖z‖ ≤ r then (Real.pi * r ^ 2)⁻¹ else 0 := by rfl

@[simp, grind =] theorem diskPDF_apply (r : ℝ) (z : ℂ) :
    diskPDF r z = if ‖z‖ ≤ r then (Real.pi * r ^ 2)⁻¹ else 0 := by rfl

private lemma diskPDF_eq_indicator (r : ℝ) :
    diskPDF r = (Metric.closedBall (0 : ℂ) r).indicator fun _ ↦ (Real.pi * r ^ 2)⁻¹ := by
  classical
  ext z; rw [diskPDF_def, Set.indicator_apply]; simp [Metric.mem_closedBall, dist_zero_right]

private lemma measurable_diskPDF (r : ℝ) : Measurable (diskPDF r) :=
  diskPDF_eq_indicator r ▸ measurable_const.indicator measurableSet_closedBall

private lemma diskPDF_nonneg (r : ℝ) (z : ℂ) : 0 ≤ diskPDF r z := by
  rw [diskPDF_def]; split_ifs <;> positivity

private lemma volume_closedBall_complex_zero {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure ℂ) (Metric.closedBall (0 : ℂ) r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  have hpi : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi]
  rw [Complex.volume_closedBall, ← ENNReal.ofReal_pow hr, hpi,
    ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm]

private lemma volume_real_closedBall_complex_zero {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure ℂ).real (Metric.closedBall (0 : ℂ) r) = Real.pi * r ^ 2 := by
  rw [measureReal_def, volume_closedBall_complex_zero hr, ENNReal.toReal_ofReal (by positivity)]

/-- For `0 < r`, `diskPDF r` is a Lebesgue probability density on `ℂ`. -/
theorem isProbabilityDensity_diskPDF {r : ℝ} (hr : 0 < r) :
    IsProbabilityDensity (diskPDF r) := by
  rw [isProbabilityDensity_def]
  refine ⟨diskPDF_nonneg r, ?_, ?_⟩
  · rw [diskPDF_eq_indicator, integrable_indicator_iff measurableSet_closedBall]
    exact integrableOn_const measure_closedBall_lt_top.ne
  · rw [diskPDF_eq_indicator, integral_indicator_const _ measurableSet_closedBall,
      volume_real_closedBall_complex_zero hr.le, smul_eq_mul, mul_inv_cancel₀ (by positivity)]

/-- Uniform Borel measure on the closed complex disk `{z : ℂ | ‖z‖ ≤ r}`. -/
def diskMeasure (r : ℝ) : Measure ℂ :=
  volume.withDensity fun z ↦ ENNReal.ofReal (diskPDF r z)

theorem diskMeasure_def (r : ℝ) :
    diskMeasure r = volume.withDensity fun z ↦ ENNReal.ofReal (diskPDF r z) := by rfl

/-- For `0 < r`, `diskMeasure r` is a Borel probability measure on `ℂ`. -/
theorem isProbabilityMeasure_diskMeasure {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (diskMeasure r) :=
  diskMeasure_def r ▸ (isProbabilityDensity_diskPDF hr).isProbabilityMeasure_withDensity

private lemma diskMeasure_apply (r : ℝ) {s : Set ℂ} (hs : MeasurableSet s) :
    diskMeasure r s =
      ENNReal.ofReal ((Real.pi * r ^ 2)⁻¹) * volume (s ∩ Metric.closedBall (0 : ℂ) r) := by
  classical
  have hind : (fun z : ℂ ↦ ENNReal.ofReal (diskPDF r z)) =
      (Metric.closedBall (0 : ℂ) r).indicator fun _ ↦ ENNReal.ofReal ((Real.pi * r ^ 2)⁻¹) := by
    ext z; rw [diskPDF_eq_indicator]; by_cases hz : z ∈ Metric.closedBall (0 : ℂ) r <;> simp [hz]
  rw [diskMeasure_def, withDensity_apply _ hs, hind,
    setLIntegral_indicator measurableSet_closedBall, setLIntegral_const, inter_comm]

private def complexUnitMulEquiv {u : ℂ} (hu : ‖u‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := u * z
  invFun z := u⁻¹ * z
  map_add' z₁ z₂ := mul_add u z₁ z₂
  map_smul' c z := by simp [Complex.real_smul, mul_left_comm]
  left_inv z := inv_mul_cancel_left₀ (norm_ne_zero_iff.mp (hu ▸ one_ne_zero)) z
  right_inv z := mul_inv_cancel_left₀ (norm_ne_zero_iff.mp (hu ▸ one_ne_zero)) z
  norm_map' z := by change ‖u * z‖ = ‖z‖; rw [norm_mul, hu, one_mul]

/-- Multiplying on the left by a nonzero complex gain `g ≠ 0` maps `diskMeasure r` (`0 < r`) to
`diskMeasure (‖g‖ * r)`. -/
theorem map_mul_diskMeasure {r : ℝ} (hr : 0 < r) {g : ℂ} (hg : g ≠ 0) :
    (diskMeasure r).map (g * ·) = diskMeasure (‖g‖ * r) := by
  have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have hu : ‖g / (‖g‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hgn.le, div_self hgn.ne']
  let rot : ℂ ≃ₗᵢ[ℝ] ℂ := complexUnitMulEquiv hu
  have hg_decomp : ∀ z : ℂ, g * z = ‖g‖ • rot z := fun z ↦ by
    change g * z = (‖g‖ : ℂ) * ((g / (‖g‖ : ℂ)) * z)
    rw [← mul_assoc, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hgn.ne')]
  ext s hs
  rw [Measure.map_apply (measurable_const_mul g) hs,
    diskMeasure_apply r (hs.preimage (measurable_const_mul g)), diskMeasure_apply (‖g‖ * r) hs]
  set E_set : Set ℂ := s ∩ Metric.closedBall (0 : ℂ) (‖g‖ * r)
  have hset_eq : (g * ·) ⁻¹' s ∩ Metric.closedBall (0 : ℂ) r = rot ⁻¹' ((‖g‖⁻¹ : ℝ) • E_set) := by
    ext z
    rw [Set.mem_inter_iff, Set.mem_preimage, Set.mem_preimage,
      Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hgn.ne'), inv_inv, ← hg_decomp z]
    simp only [E_set, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right, norm_mul,
      mul_le_mul_iff_right₀ hgn]
  have hsmul_pre : ((‖g‖⁻¹ : ℝ) • E_set) = (fun w : ℂ ↦ ‖g‖ • w) ⁻¹' E_set := by
    ext w
    exact (Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hgn.ne') E_set w).trans
      (by rw [inv_inv]; rfl)
  have hms : MeasurableSet ((‖g‖⁻¹ : ℝ) • E_set) :=
    hsmul_pre ▸ (hs.inter measurableSet_closedBall).preimage (measurable_const_smul ‖g‖)
  rw [hset_eq, rot.measurePreserving.measure_preimage hms.nullMeasurableSet,
    Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr hgn.le) E_set,
    Complex.finrank_real_complex, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2; field_simp [Real.pi_ne_zero, hr.ne', hgn.ne']

private lemma diffRenyiEntropyPowerMeasure_one_diskMeasure {r : ℝ} (hr : 0 < r) :
    diffRenyiEntropyPowerMeasure 1 (diskMeasure r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  have hd : Module.finrank ℝ ℂ ≠ 0 := by rw [Complex.finrank_real_complex]; decide
  have hd_pos : 0 < Module.finrank ℝ ℂ := by rw [Complex.finrank_real_complex]; decide
  let c : ℝ := (Real.pi * r ^ 2)⁻¹ * Real.log ((Real.pi * r ^ 2)⁻¹)
  have hfun : (fun z : ℂ ↦ diskPDF r z * Real.log (diskPDF r z)) =
      (Metric.closedBall (0 : ℂ) r).indicator fun _ ↦ c := by
    ext z; by_cases hz : ‖z‖ ≤ r <;> simp [Metric.mem_closedBall, dist_zero_right, hz, c]
  have hlog_int : Integrable (fun z : ℂ ↦ diskPDF r z * Real.log (diskPDF r z)) volume := by
    rw [hfun, integrable_indicator_iff measurableSet_closedBall]
    exact integrableOn_const measure_closedBall_lt_top.ne
  have hpir : 0 < Real.pi * r ^ 2 := by positivity
  rw [diskMeasure_def,
    diffRenyiEntropyPowerMeasure_withDensity_ofReal 1 (measurable_diskPDF r).aemeasurable,
    varianceRenyiEntropyPower_one_of_integrable hd (Eventually.of_forall (diskPDF_nonneg r))
      (measurable_diskPDF r).aemeasurable hlog_int,
    shannonEntropyPower_of_finrank_pos hd_pos, shannonDiffEntropy_def, hfun,
    integral_indicator_const _ measurableSet_closedBall,
    volume_real_closedBall_complex_zero hr.le, smul_eq_mul, Complex.finrank_real_complex]
  dsimp only [c]
  have hexp_arg : 2 / ((2 : ℕ) : ℝ) * -((Real.pi * r ^ 2) *
      ((Real.pi * r ^ 2)⁻¹ * Real.log ((Real.pi * r ^ 2)⁻¹))) = Real.log (Real.pi * r ^ 2) := by
    rw [Real.log_inv]; field_simp [hpir.ne']; ring
  rw [hexp_arg, Real.exp_log hpir]

private lemma isotropicGaussianPDF_complex_apply {σ : ℝ} (hσ : 0 < σ) (w : ℂ) :
    isotropicGaussianPDF (σ ^ 2) w =
      (2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-‖w‖ ^ 2 / (2 * σ ^ 2)) := by
  rw [isotropicGaussianPDF_apply (sq_pos_of_pos hσ) w, Complex.finrank_real_complex,
    show -((2 : ℕ) : ℝ) / 2 = (-1 : ℝ) by norm_num, Real.rpow_neg_one]

private lemma diffRenyiEntropyPowerMeasure_one_complexGaussian1D {σ : ℝ} (hσ : 0 < σ) :
    diffRenyiEntropyPowerMeasure 1 (complexGaussian1D 0 (2 * σ ^ 2)) =
      ENNReal.ofReal (2 * Real.pi * Real.exp 1 * σ ^ 2) := by
  have hd : Module.finrank ℝ ℂ ≠ 0 := by rw [Complex.finrank_real_complex]; decide
  have hd_pos : 0 < Module.finrank ℝ ℂ := by rw [Complex.finrank_real_complex]; decide
  let f : ℂ → ℝ := isotropicGaussianPDF (σ ^ 2)
  have hf_meas : Measurable f :=
    (contDiff_isotropicGaussianPDF (σ ^ 2) (k := 0)).continuous.measurable
  have hlog_eq : (fun z : ℂ ↦ f z * Real.log (f z)) =
      fun z : ℂ ↦ (-Real.log (2 * Real.pi * σ ^ 2)) * f z - (2 * σ ^ 2)⁻¹ * (‖z‖ ^ 2 * f z) := by
    ext z; dsimp only [f]
    rw [isotropicGaussianPDF_complex_apply hσ z,
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]; ring
  have hf_log : Integrable (fun z : ℂ ↦ f z * Real.log (f z)) volume := hlog_eq ▸
    ((integrable_isotropicGaussianPDF (σ ^ 2)).const_mul _).sub
      ((integrable_norm_sq_mul_isotropicGaussianPDF (σ ^ 2)).const_mul _)
  rw [complexGaussian1D_zero_eq_withDensity hσ,
    diffRenyiEntropyPowerMeasure_withDensity_ofReal 1 hf_meas.aemeasurable,
    varianceRenyiEntropyPower_one_of_integrable hd
      (Eventually.of_forall (isotropicGaussianPDF_nonneg (σ ^ 2))) hf_meas.aemeasurable hf_log,
    shannonEntropyPower_isotropicGaussianPDF (sq_pos_of_pos hσ) hd_pos]

/-- Output Lebesgue probability density of a complex AWGN channel with noise parameter `σ` driven
by a uniform disk input of output radius `R_out`. -/
def awgnOutputPDF (R_out σ : ℝ) (y : ℂ) : ℝ :=
  ∫ z : ℂ, isotropicGaussianPDF (σ ^ 2) (y - z) ∂diskMeasure R_out

theorem awgnOutputPDF_def (R_out σ : ℝ) (y : ℂ) :
    awgnOutputPDF R_out σ y =
      ∫ z : ℂ, isotropicGaussianPDF (σ ^ 2) (y - z) ∂diskMeasure R_out := by rfl

/-- Almost every point under `diskMeasure r` lies inside the closed disk `{z : ℂ | ‖z‖ ≤ r}`. -/
theorem ae_norm_le_diskMeasure (r : ℝ) : ∀ᵐ z : ℂ ∂diskMeasure r, ‖z‖ ≤ r := by
  rw [diskMeasure_def, ae_withDensity_iff (measurable_diskPDF r).ennreal_ofReal]
  refine Eventually.of_forall fun z hz ↦ ?_
  rw [ENNReal.ofReal_ne_zero_iff, diskPDF_def] at hz
  by_contra hnr; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnr] at hz; exact lt_irrefl 0 hz

private lemma integrable_kernel_diskMeasure {R_out σ : ℝ} (hR : 0 < R_out) (hσ : 0 < σ) (y : ℂ) :
    Integrable (fun z : ℂ ↦ isotropicGaussianPDF (σ ^ 2) (y - z)) (diskMeasure R_out) := by
  have := isProbabilityMeasure_diskMeasure hR
  have hcont : Continuous fun z : ℂ ↦ isotropicGaussianPDF (σ ^ 2) (y - z) :=
    (contDiff_isotropicGaussianPDF (σ ^ 2) (k := 0)).continuous.comp
      (continuous_const.sub continuous_id)
  refine Integrable.of_bound hcont.aestronglyMeasurable (2 * Real.pi * σ ^ 2)⁻¹
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (isotropicGaussianPDF_nonneg (σ ^ 2) (y - z)),
    isotropicGaussianPDF_complex_apply hσ]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity)))

private lemma awgnOutputPDF_ge_exp {R_out σ : ℝ} (hR : 0 < R_out) (hσ : 0 < σ) (y : ℂ) :
    (2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-(‖y‖ ^ 2 + R_out ^ 2) / σ ^ 2) ≤
      awgnOutputPDF R_out σ y := by
  have := isProbabilityMeasure_diskMeasure hR
  rw [awgnOutputPDF_def]
  set c : ℝ := (2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-(‖y‖ ^ 2 + R_out ^ 2) / σ ^ 2)
  have hae : ∀ᵐ z : ℂ ∂diskMeasure R_out, c ≤ isotropicGaussianPDF (σ ^ 2) (y - z) := by
    filter_upwards [ae_norm_le_diskMeasure R_out] with z hz
    dsimp only [c]; rw [isotropicGaussianPDF_complex_apply hσ]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have h1 : ‖y - z‖ ^ 2 ≤ (‖y‖ + R_out) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le y z).trans (add_le_add_right hz ‖y‖)) 2
    have hsq : ‖y - z‖ ^ 2 ≤ 2 * (‖y‖ ^ 2 + R_out ^ 2) := by nlinarith [sq_nonneg (‖y‖ - R_out)]
    have hdiv : ‖y - z‖ ^ 2 / (2 * σ ^ 2) ≤ (‖y‖ ^ 2 + R_out ^ 2) / σ ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hσ)]; nlinarith [sq_pos_of_pos hσ]
    linarith [show -‖y - z‖ ^ 2 / (2 * σ ^ 2) = -(‖y - z‖ ^ 2 / (2 * σ ^ 2)) by ring,
      show -(‖y‖ ^ 2 + R_out ^ 2) / σ ^ 2 = -((‖y‖ ^ 2 + R_out ^ 2) / σ ^ 2) by ring]
  simpa [probReal_univ] using
    integral_mono_ae (integrable_const c) (integrable_kernel_diskMeasure hR hσ y) hae

/-- Strict positivity of `awgnOutputPDF R_out σ y` everywhere on `ℂ` (`0 < R_out`, `0 < σ`). -/
theorem awgnOutputPDF_pos {R_out σ : ℝ} (hR : 0 < R_out) (hσ : 0 < σ) (y : ℂ) :
    0 < awgnOutputPDF R_out σ y :=
  lt_of_lt_of_le (by positivity) (awgnOutputPDF_ge_exp hR hσ y)

/-- Pointwise upper bound `awgnOutputPDF R_out σ y ≤ (2 * π * σ ^ 2)⁻¹` (`0 < R_out`, `0 < σ`). -/
theorem awgnOutputPDF_le {R_out σ : ℝ} (hR : 0 < R_out) (hσ : 0 < σ) (y : ℂ) :
    awgnOutputPDF R_out σ y ≤ (2 * Real.pi * σ ^ 2)⁻¹ := by
  have := isProbabilityMeasure_diskMeasure hR
  rw [awgnOutputPDF_def]
  have hm := integral_mono (integrable_kernel_diskMeasure hR hσ y) (integrable_const _) fun z ↦ by
    rw [isotropicGaussianPDF_complex_apply hσ]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity)))
  simpa [probReal_univ] using hm

/-- Continuity of `awgnOutputPDF R_out σ` on `ℂ` for `0 < R_out` and `0 < σ`. -/
theorem continuous_awgnOutputPDF {R_out σ : ℝ} (hR : 0 < R_out) (hσ : 0 < σ) :
    Continuous (awgnOutputPDF R_out σ) := by
  have := isProbabilityMeasure_diskMeasure hR
  have hcg : Continuous (isotropicGaussianPDF (σ ^ 2) : ℂ → ℝ) :=
    (contDiff_isotropicGaussianPDF (σ ^ 2) (k := 0)).continuous
  refine MeasureTheory.continuous_of_dominated (bound := fun _ : ℂ ↦ (2 * Real.pi * σ ^ 2)⁻¹)
    (fun y ↦ (hcg.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (fun y ↦ Eventually.of_forall fun z ↦ ?_) (integrable_const _)
    (Eventually.of_forall fun z ↦ hcg.comp (continuous_id.sub continuous_const))
  rw [Real.norm_of_nonneg (isotropicGaussianPDF_nonneg (σ ^ 2) (y - z)),
    isotropicGaussianPDF_complex_apply hσ]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity)))

private lemma conv_diskMeasure_complexGaussian1D {R_out σ : ℝ} (hR : 0 < R_out) (hσ : 0 < σ) :
    (diskMeasure R_out) ∗ (complexGaussian1D 0 (2 * σ ^ 2)) =
      volume.withDensity fun y : ℂ ↦ ENNReal.ofReal (awgnOutputPDF R_out σ y) := by
  have := isProbabilityMeasure_diskMeasure hR
  have hg_meas : Measurable fun w : ℂ ↦ ENNReal.ofReal (isotropicGaussianPDF (σ ^ 2) w) :=
    (contDiff_isotropicGaussianPDF (σ ^ 2) (k := 0)).continuous.measurable.ennreal_ofReal
  rw [Measure.conv_comm, complexGaussian1D_zero_eq_withDensity hσ,
    conv_withDensity_left hg_meas (diskMeasure R_out)]
  congr 1; ext y
  rw [awgnOutputPDF_def, ofReal_integral_eq_lintegral_ofReal
    (integrable_kernel_diskMeasure hR hσ y)
    (Eventually.of_forall fun z ↦ isotropicGaussianPDF_nonneg (σ ^ 2) (y - z))]

/-- For `0 < R_out` and `0 < σ`, `awgnOutputPDF R_out σ` is a Lebesgue probability density. -/
theorem isProbabilityDensity_awgnOutputPDF {R_out σ : ℝ} (hR : 0 < R_out) (hσ : 0 < σ) :
    IsProbabilityDensity (awgnOutputPDF R_out σ) := by
  have := isProbabilityMeasure_diskMeasure hR
  have hwd := conv_diskMeasure_complexGaussian1D hR hσ
  have hnn : ∀ y : ℂ, 0 ≤ awgnOutputPDF R_out σ y := fun y ↦ (awgnOutputPDF_pos hR hσ y).le
  have hlint : ∫⁻ y : ℂ, ENNReal.ofReal (awgnOutputPDF R_out σ y) = 1 := by
    have hu : (volume.withDensity fun y : ℂ ↦ ENNReal.ofReal (awgnOutputPDF R_out σ y)) univ = 1 :=
      hwd ▸ measure_univ
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
  have hint : Integrable (awgnOutputPDF R_out σ) volume :=
    ⟨(continuous_awgnOutputPDF hR hσ).measurable.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn)).mpr (hlint ▸ ENNReal.one_lt_top)⟩
  rw [isProbabilityDensity_def]; refine ⟨hnn, hint, ?_⟩
  have hof := ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)
  rw [hlint] at hof
  simpa [ENNReal.toReal_ofReal (integral_nonneg hnn)] using congrArg ENNReal.toReal hof

/-- Quadratic upper bound on `|log (awgnOutputPDF R_out σ y)|` for `0 < R_out` and `0 < σ`. -/
theorem abs_log_awgnOutputPDF_le {R_out σ : ℝ} (hR : 0 < R_out) (hσ : 0 < σ) (y : ℂ) :
    |Real.log (awgnOutputPDF R_out σ y)| ≤
      |Real.log (2 * Real.pi * σ ^ 2)| + (‖y‖ ^ 2 + R_out ^ 2) / σ ^ 2 := by
  have hpi : 0 < 2 * Real.pi * σ ^ 2 := by positivity
  have hlow := Real.log_le_log (by positivity) (awgnOutputPDF_ge_exp hR hσ y)
  rw [Real.log_mul (inv_pos.mpr hpi).ne' (Real.exp_pos _).ne', Real.log_inv, Real.log_exp] at hlow
  have hupp := Real.log_le_log (awgnOutputPDF_pos hR hσ y) (awgnOutputPDF_le hR hσ y)
  rw [Real.log_inv] at hupp
  rw [abs_le]
  exact ⟨by linarith [le_abs_self (Real.log (2 * Real.pi * σ ^ 2)),
      show -(‖y‖ ^ 2 + R_out ^ 2) / σ ^ 2 = -((‖y‖ ^ 2 + R_out ^ 2) / σ ^ 2) by ring],
    by linarith [neg_le_abs (Real.log (2 * Real.pi * σ ^ 2)),
      (by positivity : 0 ≤ (‖y‖ ^ 2 + R_out ^ 2) / σ ^ 2)]⟩

private lemma integrable_mul_log_awgnOutputPDF {R_out σ : ℝ} (hR : 0 < R_out) (hσ : 0 < σ) :
    Integrable (fun y : ℂ ↦ awgnOutputPDF R_out σ y * Real.log (awgnOutputPDF R_out σ y))
      volume := by
  have := isProbabilityMeasure_diskMeasure hR
  set q := awgnOutputPDF R_out σ
  have hq_prob := isProbabilityDensity_awgnOutputPDF hR hσ
  have hq_meas : Measurable q := (continuous_awgnOutputPDF hR hσ).measurable
  have hm2_int : Integrable (fun y : ℂ ↦ ‖y‖ ^ 2 * q y) volume := by
    refine ⟨((continuous_norm.pow 2).mul (continuous_awgnOutputPDF hR hσ))
      |>.measurable.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun y ↦ mul_nonneg (sq_nonneg _) (hq_prob.nonneg y))]
    have hmul : (fun y : ℂ ↦ ENNReal.ofReal (‖y‖ ^ 2 * q y)) =
        ((fun x ↦ ENNReal.ofReal (q x)) * fun x ↦ ENNReal.ofReal (‖x‖ ^ 2)) := by
      ext y; dsimp only [Pi.mul_apply]; rw [← ENNReal.ofReal_mul (hq_prob.nonneg y), mul_comm]
    have hnorm_meas : Measurable fun y : ℂ ↦ ENNReal.ofReal (‖y‖ ^ 2) :=
      (continuous_norm.pow 2).measurable.ennreal_ofReal
    rw [hmul, ← lintegral_withDensity_eq_lintegral_mul volume hq_meas.ennreal_ofReal hnorm_meas,
      ← conv_diskMeasure_complexGaussian1D hR hσ, Measure.lintegral_conv hnorm_meas]
    have hw_int : Integrable (fun w : ℂ ↦ ‖w‖ ^ 2) (complexGaussian1D 0 (2 * σ ^ 2)) :=
      integrable_norm_sq_complexGaussian1D 0 (2 * σ ^ 2)
    have hinner : ∀ z : ℂ, ‖z‖ ≤ R_out →
        (∫⁻ w : ℂ, ENNReal.ofReal (‖z + w‖ ^ 2) ∂complexGaussian1D 0 (2 * σ ^ 2)) ≤
          ENNReal.ofReal (2 * R_out ^ 2 + 4 * σ ^ 2) := fun z hz ↦ by
      have hpt : ∀ w : ℂ, ‖z + w‖ ^ 2 ≤ 2 * R_out ^ 2 + 2 * ‖w‖ ^ 2 := fun w ↦ by
        have h2 : ‖z + w‖ ^ 2 ≤ (R_out + ‖w‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le z w).trans (add_le_add_left hz ‖w‖)) 2
        nlinarith [sq_nonneg (R_out - ‖w‖)]
      have hb_int : Integrable (fun w : ℂ ↦ 2 * R_out ^ 2 + 2 * ‖w‖ ^ 2)
          (complexGaussian1D 0 (2 * σ ^ 2)) := (integrable_const _).add (hw_int.const_mul 2)
      refine (lintegral_mono fun w ↦ ENNReal.ofReal_le_ofReal (hpt w)).trans_eq ?_
      rw [← ofReal_integral_eq_lintegral_ofReal hb_int (Eventually.of_forall fun _ ↦ by positivity),
        integral_add (integrable_const _) (hw_int.const_mul 2), integral_const, probReal_univ,
        one_smul, integral_const_mul, integral_norm_sq_complexGaussian1D (by positivity)]
      ring_nf
    exact (lintegral_mono_ae ((ae_norm_le_diskMeasure R_out).mono hinner)).trans_lt
      (by simp [ENNReal.ofReal_lt_top])
  let C₀ : ℝ := |Real.log (2 * Real.pi * σ ^ 2)| + R_out ^ 2 / σ ^ 2
  have hmaj : Integrable (fun y : ℂ ↦ C₀ * q y + (σ ^ 2)⁻¹ * (‖y‖ ^ 2 * q y)) volume :=
    (hq_prob.integrable.const_mul C₀).add (hm2_int.const_mul (σ ^ 2)⁻¹)
  refine ⟨(hq_meas.mul (Measurable.log hq_meas)).aestronglyMeasurable,
    HasFiniteIntegral.mono' hmaj.hasFiniteIntegral (Eventually.of_forall fun y ↦ ?_)⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq_prob.nonneg y)]
  refine (mul_le_mul_of_nonneg_left (abs_log_awgnOutputPDF_le hR hσ y) (hq_prob.nonneg y)).trans_eq
    ?_
  dsimp only [C₀]; field_simp [(sq_pos_of_pos hσ).ne']; ring

/-- **Two-dimensional Shannon–Stam–Lieb entropy lower bound on `awgnOutputPDF`**: for `0 < R_out`
and `0 < σ`, `log (2πe σ² + π R_out²) ≤ shannonDiffEntropy (awgnOutputPDF R_out σ)`. -/
theorem shannonDiffEntropy_awgnOutputPDF_ge {R_out σ : ℝ} (hR : 0 < R_out) (hσ : 0 < σ) :
    Real.log (2 * Real.pi * Real.exp 1 * σ ^ 2 + Real.pi * R_out ^ 2) ≤
      shannonDiffEntropy (awgnOutputPDF R_out σ) := by
  have := isProbabilityMeasure_diskMeasure hR
  have hd : Module.finrank ℝ ℂ ≠ 0 := by rw [Complex.finrank_real_complex]; decide
  have hd_pos : 0 < Module.finrank ℝ ℂ := by rw [Complex.finrank_real_complex]; decide
  have hepi := diffRenyiEntropyPowerMeasure_one_add_le_conv
    (diskMeasure R_out) (complexGaussian1D 0 (2 * σ ^ 2))
  rw [diffRenyiEntropyPowerMeasure_one_diskMeasure hR,
    diffRenyiEntropyPowerMeasure_one_complexGaussian1D hσ,
    ← ENNReal.ofReal_add (by positivity) (by positivity), add_comm (Real.pi * R_out ^ 2),
    conv_diskMeasure_complexGaussian1D hR hσ,
    diffRenyiEntropyPowerMeasure_withDensity_ofReal 1
      (continuous_awgnOutputPDF hR hσ).measurable.aemeasurable,
    varianceRenyiEntropyPower_one_of_integrable hd
      (Eventually.of_forall fun y ↦ (awgnOutputPDF_pos hR hσ y).le)
      (continuous_awgnOutputPDF hR hσ).measurable.aemeasurable
      (integrable_mul_log_awgnOutputPDF hR hσ),
    shannonEntropyPower_of_finrank_pos hd_pos, Complex.finrank_real_complex,
    show 2 / ((2 : ℕ) : ℝ) * shannonDiffEntropy (awgnOutputPDF R_out σ) =
      shannonDiffEntropy (awgnOutputPDF R_out σ) by ring] at hepi
  have hlog := Real.log_le_log (by positivity)
    ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hepi)
  rwa [Real.log_exp] at hlog

end UniformDiskAndEPI

/-! ### Single-Letter AWGN Information Density -/

section AWGNInfoDensity

private lemma measurePreserving_integral_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} {μ : Measure α} {ν : Measure β} (hmp : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    (∫ a, g (f a) ∂μ) = ∫ b, g b ∂ν := by
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (hmp.map_eq ▸ hg)]

/-- Single-letter base-`2` information density for complex AWGN channel `y = g * x + w` driven by
uniform disk input `diskMeasure R_in`. -/
def awgnInfoDensity (g : ℂ) (R_in σ : ℝ) (x y : ℂ) : ℝ :=
  Real.logb 2 (isotropicGaussianPDF (σ ^ 2) (y - g * x) / awgnOutputPDF (‖g‖ * R_in) σ y)

theorem awgnInfoDensity_def (g : ℂ) (R_in σ : ℝ) (x y : ℂ) :
    awgnInfoDensity g R_in σ x y =
      Real.logb 2
        (isotropicGaussianPDF (σ ^ 2) (y - g * x) / awgnOutputPDF (‖g‖ * R_in) σ y) := by rfl

/-- Pushforward of `diskMeasure R_in ⊗ complexGaussian1D 0 (2 * σ ^ 2)` under `(x, w) ↦ g * x + w`
has Lebesgue density `awgnOutputPDF (‖g‖ * R_in) σ` (`g ≠ 0`, `0 < R_in`, `0 < σ`). -/
theorem map_awgnAdd_prod {g : ℂ} (hg : g ≠ 0) {R_in σ : ℝ} (hR : 0 < R_in) (hσ : 0 < σ) :
    ((diskMeasure R_in).prod (complexGaussian1D 0 (2 * σ ^ 2))).map
      (fun p : ℂ × ℂ ↦ g * p.1 + p.2) =
      volume.withDensity fun y : ℂ ↦ ENNReal.ofReal (awgnOutputPDF (‖g‖ * R_in) σ y) := by
  have := isProbabilityMeasure_diskMeasure hR
  have hcomp : (fun p : ℂ × ℂ ↦ g * p.1 + p.2) =
      (fun z : ℂ × ℂ ↦ z.1 + z.2) ∘ Prod.map (g * ·) id := rfl
  rw [hcomp, ← Measure.map_map measurable_add ((measurable_const_mul g).prodMap measurable_id),
    ← Measure.map_prod_map _ _ (measurable_const_mul g) measurable_id, Measure.map_id,
    map_mul_diskMeasure hR hg]
  exact conv_diskMeasure_complexGaussian1D (mul_pos (norm_pos_iff.mpr hg) hR) hσ

/-- Positivity of input disk radius `√P_k` and output disk radius `‖g‖ * √P_k` for `0 < P_k` and
`g ≠ 0`. -/
theorem awgnOutRadius_pos {P_k : ℝ} (hPk : 0 < P_k) {g : ℂ} (hg : g ≠ 0) :
    0 < Real.sqrt P_k ∧ 0 < ‖g‖ * Real.sqrt P_k :=
  ⟨Real.sqrt_pos.mpr hPk, mul_pos (norm_pos_iff.mpr hg) (Real.sqrt_pos.mpr hPk)⟩

/-- Expectation lower bound for `awgnInfoDensity` under `(x, w) ~ diskMeasure (√P_k) ⊗ N_ℂ(0, 2σ²)`:
`log₂(1 + P_k / (2σ²e) * ‖g‖²) ≤ ∫ p, awgnInfoDensity g (√P_k) σ p.1 (g * p.1 + p.2)`. -/
theorem integral_awgnInfoDensity_ge {P_k σ : ℝ} (hPk : 0 < P_k) (hσ : 0 < σ) {g : ℂ} (hg : g ≠ 0) :
    Integrable (fun p : ℂ × ℂ ↦ awgnInfoDensity g (Real.sqrt P_k) σ p.1 (g * p.1 + p.2))
        ((diskMeasure (Real.sqrt P_k)).prod (complexGaussian1D 0 (2 * σ ^ 2))) ∧
      Real.logb 2 (1 + P_k / (2 * σ ^ 2 * Real.exp 1) * ‖g‖ ^ 2) ≤
        ∫ p : ℂ × ℂ, awgnInfoDensity g (Real.sqrt P_k) σ p.1 (g * p.1 + p.2)
          ∂((diskMeasure (Real.sqrt P_k)).prod (complexGaussian1D 0 (2 * σ ^ 2))) := by
  obtain ⟨hR_in, hR_out⟩ := awgnOutRadius_pos hPk hg
  set R_in : ℝ := Real.sqrt P_k; set R_out : ℝ := ‖g‖ * R_in
  have := isProbabilityMeasure_diskMeasure hR_in
  set J₀ := (diskMeasure R_in).prod (complexGaussian1D 0 (2 * σ ^ 2))
  set q := awgnOutputPDF R_out σ
  set q_meas : Measure ℂ := volume.withDensity fun y ↦ ENNReal.ofReal (q y)
  have hq_meas_eq : J₀.map (fun p : ℂ × ℂ ↦ g * p.1 + p.2) = q_meas :=
    map_awgnAdd_prod hg hR_in hσ
  have hpt : ∀ p : ℂ × ℂ, awgnInfoDensity g R_in σ p.1 (g * p.1 + p.2) =
      (Real.log (isotropicGaussianPDF (σ ^ 2) p.2) - Real.log (q (g * p.1 + p.2))) /
        Real.log 2 := fun p ↦ by
    rw [awgnInfoDensity_def, add_sub_cancel_left, Real.logb,
      Real.log_div (isotropicGaussianPDF_pos (sq_pos_of_pos hσ) p.2).ne'
        (awgnOutputPDF_pos hR_out hσ (g * p.1 + p.2)).ne']
  have hw_sq_int : Integrable (fun w : ℂ ↦ ‖w‖ ^ 2) (complexGaussian1D 0 (2 * σ ^ 2)) :=
    integrable_norm_sq_complexGaussian1D 0 (2 * σ ^ 2)
  have hlog_w_eq : (fun w : ℂ ↦ Real.log (isotropicGaussianPDF (σ ^ 2) w)) =
      fun w : ℂ ↦ -Real.log (2 * Real.pi * σ ^ 2) - (2 * σ ^ 2)⁻¹ * ‖w‖ ^ 2 := by
    ext w; rw [isotropicGaussianPDF_complex_apply hσ w,
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]; ring
  have hlog_w_int₀ : Integrable (fun w : ℂ ↦ Real.log (isotropicGaussianPDF (σ ^ 2) w))
      (complexGaussian1D 0 (2 * σ ^ 2)) :=
    hlog_w_eq ▸ (integrable_const _).sub (hw_sq_int.const_mul _)
  have hmp_snd : MeasurePreserving Prod.snd J₀ (complexGaussian1D 0 (2 * σ ^ 2)) :=
    measurePreserving_snd
  have hlog_w_int : Integrable (fun p : ℂ × ℂ ↦ Real.log (isotropicGaussianPDF (σ ^ 2) p.2)) J₀ :=
    (hmp_snd.integrable_comp hlog_w_int₀.aestronglyMeasurable).mpr hlog_w_int₀
  have hlog_w_val : (∫ p : ℂ × ℂ, Real.log (isotropicGaussianPDF (σ ^ 2) p.2) ∂J₀) =
      -Real.log (2 * Real.pi * Real.exp 1 * σ ^ 2) := by
    rw [measurePreserving_integral_comp hmp_snd hlog_w_int₀.aestronglyMeasurable,
      hlog_w_eq, integral_sub (integrable_const _) (hw_sq_int.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_norm_sq_complexGaussian1D (by positivity),
      inv_mul_cancel₀ (by positivity : (2 * σ ^ 2) ≠ 0),
      show 2 * Real.pi * Real.exp 1 * σ ^ 2 = (2 * Real.pi * σ ^ 2) * Real.exp 1 by ring,
      Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]; ring
  have hq_meas_fun : Measurable q := (continuous_awgnOutputPDF hR_out hσ).measurable
  have hq_log_wd : Integrable (fun y : ℂ ↦ Real.log (q y)) q_meas := by
    rw [integrable_withDensity_iff hq_meas_fun.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine (integrable_mul_log_awgnOutputPDF hR_out hσ).congr (Eventually.of_forall fun y ↦ ?_)
    dsimp only [q, smul_eq_mul]
    rw [ENNReal.toReal_ofReal (awgnOutputPDF_pos hR_out hσ y).le, mul_comm]
  have hadd_meas : Measurable fun p : ℂ × ℂ ↦ g * p.1 + p.2 :=
    ((measurable_const_mul g).comp measurable_fst).add measurable_snd
  have hmp_add : MeasurePreserving (fun p : ℂ × ℂ ↦ g * p.1 + p.2) J₀ q_meas :=
    ⟨hadd_meas, hq_meas_eq⟩
  have hlog_q_int : Integrable (fun p : ℂ × ℂ ↦ Real.log (q (g * p.1 + p.2))) J₀ :=
    (hmp_add.integrable_comp hq_log_wd.aestronglyMeasurable).mpr hq_log_wd
  have hlog_q_val : (∫ p : ℂ × ℂ, Real.log (q (g * p.1 + p.2)) ∂J₀) = -shannonDiffEntropy q := by
    rw [measurePreserving_integral_comp hmp_add hq_log_wd.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hq_meas_fun.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      shannonDiffEntropy_def, neg_neg]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [smul_eq_mul]; rw [ENNReal.toReal_ofReal (awgnOutputPDF_pos hR_out hσ y).le]
  have hint_total : Integrable (fun p : ℂ × ℂ ↦ awgnInfoDensity g R_in σ p.1 (g * p.1 + p.2)) J₀ :=
    by simp_rw [hpt]; exact (hlog_w_int.sub hlog_q_int).div_const (Real.log 2)
  refine ⟨hint_total, ?_⟩
  simp_rw [hpt]
  rw [integral_div, integral_sub hlog_w_int hlog_q_int, hlog_w_val, hlog_q_val, Real.logb]
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
  have hepi := shannonDiffEntropy_awgnOutputPDF_ge hR_out hσ
  have hR_out_sq : R_out ^ 2 = ‖g‖ ^ 2 * P_k := by
    dsimp only [R_out, R_in]; rw [mul_pow, Real.sq_sqrt hPk.le]
  rw [hR_out_sq] at hepi
  have hratio : 1 + P_k / (2 * σ ^ 2 * Real.exp 1) * ‖g‖ ^ 2 =
      (2 * Real.pi * Real.exp 1 * σ ^ 2 + Real.pi * (‖g‖ ^ 2 * P_k)) /
        (2 * Real.pi * Real.exp 1 * σ ^ 2) := by
    field_simp [Real.pi_ne_zero, (Real.exp_pos 1).ne', (sq_pos_of_pos hσ).ne']
  rw [hratio, Real.log_div (by positivity) (by positivity)]; linarith

end AWGNInfoDensity

end Papers.arxiv_2205_12193
end

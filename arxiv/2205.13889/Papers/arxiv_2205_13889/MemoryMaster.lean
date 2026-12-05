module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Rybczyński, Zbigniew Włodarczyk,
   "Non-exponential decay in classical stochastic processes with memory", arXiv:2205.13889 (v1),
   https://arxiv.org/abs/2205.13889, DOI: https://doi.org/10.5506/APhysPolB.54.2-A2. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LinearScalar
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Non-Local Master Equation with Memory (Section 3, Part 1)

Formalizes Section 3, Part 1 (`sec:Non-local_master_equation_with_memory`) of Rybczyński and
Włodarczyk (arXiv:2205.13889v1): Lorentzian spectrum `lorentzianSpectrum` (Eq. (7)), exponential
correlator `expCorrelator` (Eq. (8)), Fourier-cosine transform and Footnote 3 erratum
`footnote_lorentzian_counterexample`, covariance `memoryKernel` (Eq. (6)), ensemble averaging
`master_expectation_hasDerivWithinAt` and `master_expectation_isMasterVolterraSol` (Eq. (5) ->
Eq. (9)), Volterra-ODE equivalence `isMasterVolterraSol_iff_isDampedDecayODEOn` (Eq. (9) <->
Eq. (10)), `ODE.IsSecondOrderLinearSolOn` bridge, and stochastic witness
`exists_stochastic_master_witness`. Standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2205_13889

open MeasureTheory ProbabilityTheory Set Filter
open scoped ProbabilityTheory ENNReal NNReal Topology

/-! ### 1. Lorentzian Spectrum, Exponential Correlator, and Footnote 3 -/

/-- Lorentzian noise spectrum $G(\omega) = v \tau / (1 + \omega^2 \tau^2)$ (Eq. (7)). -/
noncomputable def lorentzianSpectrum (v τ ω : ℝ) : ℝ := v * τ / (1 + ω ^ 2 * τ ^ 2)
theorem lorentzianSpectrum_def (v τ : ℝ) :
    lorentzianSpectrum v τ = fun ω ↦ v * τ / (1 + ω ^ 2 * τ ^ 2) := by rfl
@[simp, grind =] theorem lorentzianSpectrum_apply (v τ ω : ℝ) :
    lorentzianSpectrum v τ ω = v * τ / (1 + ω ^ 2 * τ ^ 2) := by rfl
theorem lorentzianSpectrum_neg (v τ ω : ℝ) :
    lorentzianSpectrum v τ (-ω) = lorentzianSpectrum v τ ω := by
  simp only [lorentzianSpectrum_apply, neg_sq]
theorem lorentzianSpectrum_nonneg {v τ : ℝ} (hv : 0 ≤ v) (hτ : 0 ≤ τ) (ω : ℝ) :
    0 ≤ lorentzianSpectrum v τ ω := by rw [lorentzianSpectrum_apply]; positivity
theorem continuous_lorentzianSpectrum (v τ : ℝ) : Continuous (lorentzianSpectrum v τ) := by
  simp only [lorentzianSpectrum_def]
  exact Continuous.div continuous_const (continuous_const.add (by fun_prop)) fun ω ↦ by positivity

/-- Exponential noise correlation function $f(t) = e^{-|t|/\tau}$ (Eq. (8)). -/
noncomputable def expCorrelator (τ t : ℝ) : ℝ := Real.exp (-|t| / τ)
theorem expCorrelator_def (τ : ℝ) : expCorrelator τ = fun t ↦ Real.exp (-|t| / τ) := by rfl
@[simp, grind =] theorem expCorrelator_apply (τ t : ℝ) :
    expCorrelator τ t = Real.exp (-|t| / τ) := by rfl
theorem expCorrelator_zero (τ : ℝ) : expCorrelator τ 0 = 1 := by simp [expCorrelator_apply]
theorem expCorrelator_neg (τ t : ℝ) : expCorrelator τ (-t) = expCorrelator τ t := by
  simp [expCorrelator_apply, abs_neg]
theorem expCorrelator_nonneg (τ t : ℝ) : 0 ≤ expCorrelator τ t := (Real.exp_pos _).le
theorem expCorrelator_pos (τ t : ℝ) : 0 < expCorrelator τ t := Real.exp_pos _
theorem expCorrelator_of_nonneg (τ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    expCorrelator τ t = Real.exp (-t / τ) := by rw [expCorrelator_apply, abs_of_nonneg ht]
theorem continuous_expCorrelator (τ : ℝ) : Continuous (expCorrelator τ) := by
  simp only [expCorrelator_def]; fun_prop

private lemma lorentzianSpectrum_eq_cauchyPDFReal (v : ℝ) {τ : ℝ} (hτ : 0 < τ) (ω : ℝ) :
    lorentzianSpectrum v τ ω = (Real.pi * v) * cauchyPDFReal 0 (Real.toNNReal τ⁻¹) ω := by
  rw [lorentzianSpectrum_apply, cauchyPDFReal_def 0 (Real.toNNReal τ⁻¹) ω,
    Real.coe_toNNReal τ⁻¹ (inv_nonneg.mpr hτ.le)]
  have hτ0 : τ ≠ 0 := hτ.ne'; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [sub_zero]; field_simp; ring

theorem integrable_lorentzianSpectrum (v : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    Integrable (lorentzianSpectrum v τ) := by
  rw [show lorentzianSpectrum v τ = fun ω ↦
      (Real.pi * v) * cauchyPDFReal 0 (Real.toNNReal τ⁻¹) ω from
    funext (lorentzianSpectrum_eq_cauchyPDFReal v hτ)]
  exact (integrable_cauchyPDFReal 0).const_mul (Real.pi * v)

private lemma integrable_lorentzianSpectrum_cexp (v : ℝ) {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    Integrable fun ω : ℝ ↦ (lorentzianSpectrum v τ ω : ℂ) * Complex.exp (Complex.I * ω * t) :=
  (integrable_lorentzianSpectrum v hτ).mono
    ((Complex.continuous_ofReal.comp (continuous_lorentzianSpectrum v τ)).mul
      (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul
          continuous_const))).aestronglyMeasurable
    (.of_forall fun ω ↦ by
      rw [norm_mul, show Complex.I * (ω : ℂ) * t = ((ω * t : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs])

private lemma lorentzian_cexp_re (v τ t ω : ℝ) :
    RCLike.re ((lorentzianSpectrum v τ ω : ℂ) * Complex.exp (Complex.I * ω * t)) =
      lorentzianSpectrum v τ ω * Real.cos (ω * t) := by
  rw [RCLike.re_to_complex, show Complex.I * (ω : ℂ) * t = ((ω * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- Exact full-line Fourier integral of the Lorentzian spectrum:
$\int_{-\infty}^{\infty} G(\omega) e^{i \omega t}\,d\omega = \pi v e^{-|t|/\tau}$. -/
theorem integral_lorentzianSpectrum_cexp (v : ℝ) {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    (∫ ω : ℝ, (lorentzianSpectrum v τ ω : ℂ) * Complex.exp (Complex.I * ω * t)) =
      (Real.pi * v * expCorrelator τ t : ℂ) := by
  let γ : ℝ≥0 := Real.toNNReal τ⁻¹
  have hγ_coe : (γ : ℝ) = τ⁻¹ := Real.coe_toNNReal τ⁻¹ (inv_nonneg.mpr hτ.le)
  have hγ : γ ≠ 0 := fun h ↦ (inv_ne_zero hτ.ne') (hγ_coe.symm.trans (by simp [h]))
  have hrew : (fun ω : ℝ ↦ (lorentzianSpectrum v τ ω : ℂ) * Complex.exp (Complex.I * ω * t)) =
      fun ω : ℝ ↦ (Real.pi * v : ℂ) *
        (Complex.exp ((t : ℂ) * ω * Complex.I) * (cauchyPDFReal 0 γ ω : ℂ)) := by
    ext ω; rw [lorentzianSpectrum_eq_cauchyPDFReal v hτ ω]
    change ((Real.pi * v * cauchyPDFReal 0 γ ω : ℝ) : ℂ) * Complex.exp (Complex.I * ω * t) = _
    push_cast; ring
  rw [hrew, integral_const_mul,
    TauCeti.Probability.integral_exp_mul_I_mul_cauchyPDFReal_zero_loc hγ t, expCorrelator_apply,
    show -((γ : ℝ) * |t|) = -|t| / τ by rw [hγ_coe]; ring_nf]

/-- Exact full-line Fourier cosine integral of the Lorentzian spectrum. -/
theorem integral_lorentzianSpectrum_cos (v : ℝ) {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    ∫ ω : ℝ, lorentzianSpectrum v τ ω * Real.cos (ω * t) = Real.pi * v * expCorrelator τ t := by
  rw [show (fun ω : ℝ ↦ lorentzianSpectrum v τ ω * Real.cos (ω * t)) = fun ω : ℝ ↦
      RCLike.re ((lorentzianSpectrum v τ ω : ℂ) * Complex.exp (Complex.I * ω * t)) from
      funext fun ω ↦ (lorentzian_cexp_re v τ t ω).symm,
    integral_re (integrable_lorentzianSpectrum_cexp v hτ t),
    integral_lorentzianSpectrum_cexp v hτ t, RCLike.re_to_complex]; norm_cast

/-- Exact half-line Fourier cosine integral of the Lorentzian spectrum:
$\int_0^{\infty} G(\omega) \cos(\omega t)\,d\omega = \frac{\pi}{2} v e^{-|t|/\tau}$. -/
theorem integral_Ioi_lorentzianSpectrum_cos (v : ℝ) {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    ∫ ω in Set.Ioi (0 : ℝ), lorentzianSpectrum v τ ω * Real.cos (ω * t) =
      (Real.pi / 2) * v * expCorrelator τ t := by
  let g : ℝ → ℝ := fun ω ↦ lorentzianSpectrum v τ ω * Real.cos (ω * t)
  have hg_int : Integrable g := (integrable_lorentzianSpectrum v hτ).mono
    ((continuous_lorentzianSpectrum v τ).mul
      (Real.continuous_cos.comp (continuous_id.mul continuous_const))).aestronglyMeasurable
    (.of_forall fun ω ↦ by
      simpa only [g, Real.norm_eq_abs, abs_mul] using
        mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
  have hIic : ∫ ω in Set.Iic (0 : ℝ), g ω = ∫ ω in Set.Ioi (0 : ℝ), g ω := by
    have hcomp := integral_comp_neg_Ioi (0 : ℝ) g
    simp only [neg_zero] at hcomp; rw [← hcomp]
    exact setIntegral_congr_fun measurableSet_Ioi fun ω _ ↦ by
      simp only [g, lorentzianSpectrum_neg, neg_mul, Real.cos_neg]
  have hsum : 2 * ∫ ω in Set.Ioi (0 : ℝ), g ω = Real.pi * v * expCorrelator τ t := by
    rw [two_mul]; nth_rw 1 [← hIic]
    exact (intervalIntegral.integral_Iic_add_Ioi hg_int.integrableOn hg_int.integrableOn).trans
      (integral_lorentzianSpectrum_cos v hτ t)
  linarith

private lemma re_integral_Ioi_lorentzianSpectrum_cexp (v : ℝ) {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    (∫ ω in Set.Ioi (0 : ℝ),
      (lorentzianSpectrum v τ ω : ℂ) * Complex.exp (Complex.I * ω * t)).re =
      (Real.pi / 2) * v * expCorrelator τ t := by
  rw [← RCLike.re_to_complex,
    ← integral_re ((integrable_lorentzianSpectrum_cexp v hτ t).integrableOn (s := Set.Ioi 0)),
    setIntegral_congr_fun measurableSet_Ioi fun ω _ ↦ lorentzian_cexp_re v τ t ω,
    integral_Ioi_lorentzianSpectrum_cos v hτ t]

/-- General discrepancy for Footnote 3 (`zeno_par_APPB.tex:94`): for `v, τ, t > 0`,
`v * e^{|t|/τ} ≠ v * e^{-|t|/τ}` and neither the half-line nor full-line Fourier integral equals
`v * e^{-|t|/τ}`. -/
theorem footnote_lorentzian_discrepancy {v τ t : ℝ} (hv : 0 < v) (hτ : 0 < τ) (ht : 0 < t) :
    v * Real.exp (|t| / τ) ≠ v * expCorrelator τ t ∧
      (∫ ω in Set.Ioi (0 : ℝ), (lorentzianSpectrum v τ ω : ℂ) * Complex.exp (Complex.I * ω * t)) ≠
        (v * expCorrelator τ t : ℂ) ∧
      (∫ ω : ℝ, (lorentzianSpectrum v τ ω : ℂ) * Complex.exp (Complex.I * ω * t)) ≠
        (v * expCorrelator τ t : ℂ) := by
  have hpos := expCorrelator_pos τ t
  refine ⟨ne_of_gt <| mul_lt_mul_of_pos_left (by
    rw [expCorrelator_apply, Real.exp_lt_exp, neg_div]
    linarith [div_pos (abs_pos.mpr ht.ne') hτ]) hv, fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hre := congrArg Complex.re heq
    rw [re_integral_Ioi_lorentzianSpectrum_cexp v hτ t, ← Complex.ofReal_mul, Complex.ofReal_re]
      at hre
    linarith [mul_lt_mul_of_pos_right (by linarith [Real.pi_gt_three] : 1 < Real.pi / 2)
      (mul_pos hv hpos)]
  · rw [integral_lorentzianSpectrum_cexp v hτ t] at heq
    have hre := congrArg Complex.re heq
    simp only [← Complex.ofReal_mul, Complex.ofReal_re] at hre
    linarith [mul_lt_mul_of_pos_right (by linarith [Real.pi_gt_three] : 1 < Real.pi)
      (mul_pos hv hpos)]

/-- Concrete Footnote 3 erratum counterexample at `v = 1`, `τ = 1`, `t = 1`. -/
theorem footnote_lorentzian_counterexample :
    (1 : ℝ) * Real.exp (|(1 : ℝ)| / 1) ≠ 1 * expCorrelator 1 1 ∧
      (∫ ω in Set.Ioi (0 : ℝ),
        (lorentzianSpectrum 1 1 ω : ℂ) * Complex.exp (Complex.I * ω * 1)) ≠
        ((1 : ℝ) * Real.exp (|(1 : ℝ)| / 1) : ℂ) ∧
      (∫ ω in Set.Ioi (0 : ℝ),
        (lorentzianSpectrum 1 1 ω : ℂ) * Complex.exp (Complex.I * ω * 1)) ≠
        ((1 : ℝ) * expCorrelator 1 1 : ℂ) := by
  have hdisc := footnote_lorentzian_discrepancy zero_lt_one zero_lt_one zero_lt_one
  refine ⟨hdisc.1, fun heq ↦ ?_, hdisc.2.1⟩
  have hre := congrArg Complex.re heq
  have h1 : (∫ ω in Set.Ioi (0 : ℝ),
      (lorentzianSpectrum 1 1 ω : ℂ) * Complex.exp (Complex.I * ω * (1 : ℝ))).re =
      (Real.pi / 2) * 1 * expCorrelator 1 1 :=
    re_integral_Ioi_lorentzianSpectrum_cexp 1 zero_lt_one 1
  simp only [Complex.ofReal_one] at h1
  rw [h1] at hre
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_re,
    show |(1 : ℝ)| / 1 = 1 by norm_num] at hre
  nlinarith [expCorrelator_pos 1 1,
    (by rw [expCorrelator_apply, Real.exp_lt_one_iff]; norm_num : expCorrelator 1 1 < 1),
    Real.pi_lt_four, Real.add_one_lt_exp one_ne_zero]

/-! ### 2. Memory Kernel and Averaging of the Stochastic Master Equation -/

/-- Two-time memory kernel $\kappa(t, s) = \mathrm{Cov}(\eta(t), \eta(s))$ (Eq. (6)). -/
noncomputable def memoryKernel {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (η : Ω → ℝ → ℝ) (t s : ℝ) : ℝ :=
  ProbabilityTheory.covariance (fun ω ↦ η ω t) (fun ω ↦ η ω s) μ
theorem memoryKernel_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (η : Ω → ℝ → ℝ) :
    memoryKernel μ η = fun t s ↦
      ProbabilityTheory.covariance (fun ω ↦ η ω t) (fun ω ↦ η ω s) μ := by rfl
@[simp, grind =] theorem memoryKernel_apply {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (η : Ω → ℝ → ℝ) (t s : ℝ) : memoryKernel μ η t s =
      ProbabilityTheory.covariance (fun ω ↦ η ω t) (fun ω ↦ η ω s) μ := by rfl
theorem memoryKernel_symm {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (η : Ω → ℝ → ℝ) (t s : ℝ) :
    memoryKernel μ η t s = memoryKernel μ η s t := ProbabilityTheory.covariance_comm _ _
theorem memoryKernel_diag_eq_variance {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {η : Ω → ℝ → ℝ} {t : ℝ} (hη : AEMeasurable (fun ω ↦ η ω t) μ) :
    memoryKernel μ η t t = ProbabilityTheory.variance (fun ω ↦ η ω t) μ :=
  ProbabilityTheory.covariance_self hη
theorem memoryKernel_eq_integral_mul_of_mean_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {η : Ω → ℝ → ℝ} {t s : ℝ}
    (ht : MemLp (fun ω ↦ η ω t) 2 μ) (hs : MemLp (fun ω ↦ η ω s) 2 μ)
    (hmean : ∫ ω, η ω t ∂μ = 0) :
    memoryKernel μ η t s = ∫ ω, η ω t * η ω s ∂μ := by
  rw [memoryKernel_apply, ProbabilityTheory.covariance_eq_sub ht hs, hmean, zero_mul, sub_zero]; rfl

/-- Ensemble averaging of the stochastic non-local master equation (Eq. (5) $\to$ Eq. (9)). -/
theorem master_expectation_hasDerivWithinAt
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P η : Ω → ℝ → ℝ} {κ : ℝ → ℝ} {t T : ℝ} (ht : 0 ≤ t) (htT : t < T)
    (hP_meas : ∀ u ∈ Set.Icc 0 T, AEStronglyMeasurable (fun ω ↦ P ω u) μ)
    (hP_int : Integrable (fun ω ↦ P ω t) μ)
    (hP_deriv : ∀ u ∈ Set.Icc 0 T, ∀ ω, HasDerivWithinAt (P ω)
      (-(∫ s in (0 : ℝ)..u, κ (u - s) * P ω s) + η ω u) (Set.Ici 0) u)
    {B : Ω → ℝ} (hB_int : Integrable B μ)
    (hB_bound : ∀ u ∈ Set.Icc 0 T, ∀ ω,
      |-(∫ s in (0 : ℝ)..u, κ (u - s) * P ω s) + η ω u| ≤ B ω)
    (hη_int : Integrable (fun ω ↦ η ω t) μ) (hη_mean : ∫ ω, η ω t ∂μ = 0)
    (hκP_int : Integrable (fun p : Ω × ℝ ↦ κ (t - p.2) * P p.1 p.2)
      (μ.prod (volume.restrict (Set.Ioc 0 t)))) :
    HasDerivWithinAt (fun u ↦ ∫ ω, P ω u ∂μ)
      (-∫ s in (0 : ℝ)..t, κ (t - s) * ∫ ω, P ω s ∂μ) (Set.Ici 0) t := by
  let F : ℝ → Ω → ℝ := fun u ω ↦ P ω u
  let F' : ℝ → Ω → ℝ := fun u ω ↦ -(∫ s in (0 : ℝ)..u, κ (u - s) * P ω s) + η ω u
  let K : Set ℝ := Set.Icc 0 T
  have htK : t ∈ K := ⟨ht, htT.le⟩
  have hK_nhds : K ∈ 𝓝[Set.Ici 0] t := Filter.mem_of_superset
    (inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds htT)) fun _ hu ↦ ⟨hu.1, hu.2.le⟩
  have hlip : ∀ u ∈ K, ∀ ω, ‖F u ω - F t ω‖ ≤ B ω * ‖u - t‖ := fun u hu ω ↦
    (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr ↦ (hP_deriv r hr ω).mono Set.Icc_subset_Ici_self)
      (fun r hr ↦ hB_bound r hr ω) htK hu
  let U : Set ℝ := K ∩ Metric.ball t 1
  have hU_punct : U ∩ (Set.Ici (0 : ℝ) \ {t}) ∈ 𝓝[Set.Ici (0 : ℝ) \ {t}] t := Filter.inter_mem
    (nhdsWithin_mono t sdiff_subset <| Filter.inter_mem hK_nhds
      (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t one_pos))) self_mem_nhdsWithin
  have hF_int_U : ∀ u ∈ U, Integrable (F u) μ := fun u hu ↦
    integrable_of_norm_sub_le (hP_meas u hu.1) hP_int hB_int <| .of_forall fun ω ↦ by
      rw [norm_sub_rev]
      exact (hlip u hu.1 ω).trans (mul_le_of_le_one_right
        ((abs_nonneg _).trans (hB_bound t htK ω)) (Metric.mem_ball.mp hu.2).le)
  have hslope_int : Tendsto (slope (fun u ↦ ∫ ω, F u ω ∂μ) t)
      (𝓝[Set.Ici (0 : ℝ) \ {t}] t) (𝓝 (∫ ω, F' t ω ∂μ)) := by
    rw [tendsto_congr' (show slope (fun u ↦ ∫ ω, F u ω ∂μ) t =ᶠ[𝓝[Set.Ici (0 : ℝ) \ {t}] t]
        fun u ↦ ∫ ω, slope (F · ω) t u ∂μ by
      filter_upwards [hU_punct] with u hu; simp_rw [slope_def_module, smul_eq_mul]
      rw [← integral_sub (hF_int_U u hu.1) hP_int, integral_const_mul])]
    refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hB_int
      (.of_forall fun ω ↦ hasDerivWithinAt_iff_tendsto_slope.mp (hP_deriv t htK ω))
    · filter_upwards [hU_punct] with u hu
      exact ((hP_meas u hu.1.1).sub (hP_meas t htK)).const_smul (u - t)⁻¹
    · filter_upwards [hU_punct] with u hu; refine .of_forall fun ω ↦ ?_
      have hne : ‖u - t‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hu.2.2)
      rw [slope_def_module, norm_smul, norm_inv, Real.norm_eq_abs, ← Real.norm_eq_abs (u - t)]
      exact (mul_le_mul_of_nonneg_left (hlip u hu.1.1 ω) (inv_nonneg.mpr (norm_nonneg _))).trans_eq
        (by rw [← mul_assoc, mul_comm _ (B ω), mul_assoc, inv_mul_cancel₀ hne, mul_one])
  have hIω_int : Integrable (fun ω ↦ ∫ s in (0 : ℝ)..t, κ (t - s) * P ω s) μ := by
    simp_rw [intervalIntegral.integral_of_le ht]; exact hκP_int.integral_prod_left
  have hFubini : ∫ ω, (∫ s in (0 : ℝ)..t, κ (t - s) * P ω s) ∂μ =
      ∫ s in (0 : ℝ)..t, κ (t - s) * ∫ ω, P ω s ∂μ := by
    simp_rw [intervalIntegral.integral_of_le ht]; rw [integral_integral_swap hκP_int]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ integral_const_mul (κ (t - s)) (P · s)
  have hval : ∫ ω, F' t ω ∂μ = -∫ s in (0 : ℝ)..t, κ (t - s) * ∫ ω, P ω s ∂μ := by
    rw [show (∫ ω, F' t ω ∂μ) = (∫ ω, -(∫ s in (0 : ℝ)..t, κ (t - s) * P ω s) ∂μ) +
        ∫ ω, η ω t ∂μ from integral_add hIω_int.neg hη_int,
      integral_neg, hη_mean, add_zero, hFubini]
  exact hval ▸ hasDerivWithinAt_iff_tendsto_slope.mpr hslope_int

/-! ### 3. Volterra Equation, Damped Decay ODE, and Stochastic Witness -/

/-- Survival probability Volterra integro-differential equation (Eq. (9)). -/
def IsMasterVolterraSol (γ τ : ℝ) (S : ℝ → ℝ) : Prop :=
  ContinuousOn S (Set.Ici 0) ∧ S 0 = 1 ∧ ∀ t ∈ Set.Ici (0 : ℝ),
    HasDerivWithinAt S (-∫ s in (0 : ℝ)..t, γ * expCorrelator τ (t - s) * S s) (Set.Ici 0) t
theorem isMasterVolterraSol_def (γ τ : ℝ) (S : ℝ → ℝ) :
    IsMasterVolterraSol γ τ S = (ContinuousOn S (Set.Ici 0) ∧ S 0 = 1 ∧ ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt S (-∫ s in (0 : ℝ)..t, γ * expCorrelator τ (t - s) * S s)
        (Set.Ici 0) t) := by rfl
@[simp, grind =] theorem isMasterVolterraSol_iff (γ τ : ℝ) (S : ℝ → ℝ) :
    IsMasterVolterraSol γ τ S ↔ ContinuousOn S (Set.Ici 0) ∧ S 0 = 1 ∧ ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt S (-∫ s in (0 : ℝ)..t, γ * expCorrelator τ (t - s) * S s)
        (Set.Ici 0) t := by rfl

/-- Second-order damped decay ODE on $[0, \infty)$ (Eq. (10)), with $S(0) = 1$, $S'(0) = 0$. -/
def IsDampedDecayODEOn (γ τ : ℝ) (S : ℝ → ℝ) : Prop :=
  ∃ S' : ℝ → ℝ, (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt S (S' t) (Set.Ici 0) t) ∧
    (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt S' (-(1 / τ) * S' t - γ * S t) (Set.Ici 0) t) ∧
    S 0 = 1 ∧ S' 0 = 0
theorem isDampedDecayODEOn_def (γ τ : ℝ) (S : ℝ → ℝ) :
    IsDampedDecayODEOn γ τ S = (∃ S' : ℝ → ℝ,
      (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt S (S' t) (Set.Ici 0) t) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt S' (-(1 / τ) * S' t - γ * S t) (Set.Ici 0) t) ∧
      S 0 = 1 ∧ S' 0 = 0) := by rfl
@[simp, grind =] theorem isDampedDecayODEOn_iff (γ τ : ℝ) (S : ℝ → ℝ) :
    IsDampedDecayODEOn γ τ S ↔ ∃ S' : ℝ → ℝ,
      (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt S (S' t) (Set.Ici 0) t) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt S' (-(1 / τ) * S' t - γ * S t) (Set.Ici 0) t) ∧
      S 0 = 1 ∧ S' 0 = 0 := by rfl

/-- Direct corollary connecting `master_expectation_hasDerivWithinAt` to `IsMasterVolterraSol`
when $\kappa(u) = \gamma e^{-|u|/\tau}$ and $\mathbb{E}[P(0)] = 1$. -/
theorem master_expectation_isMasterVolterraSol
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P η : Ω → ℝ → ℝ} {κ : ℝ → ℝ} {γ τ : ℝ}
    (hκ : ∀ u, κ u = γ * expCorrelator τ u) (hP0 : ∫ ω, P ω 0 ∂μ = 1)
    (hP_meas : ∀ t ∈ Set.Ici (0 : ℝ), AEStronglyMeasurable (fun ω ↦ P ω t) μ)
    (hP_int : ∀ t ∈ Set.Ici (0 : ℝ), Integrable (fun ω ↦ P ω t) μ)
    (hP_deriv : ∀ t ∈ Set.Ici (0 : ℝ), ∀ ω, HasDerivWithinAt (P ω)
      (-(∫ s in (0 : ℝ)..t, κ (t - s) * P ω s) + η ω t) (Set.Ici 0) t)
    (hB_loc : ∀ T ∈ Set.Ici (0 : ℝ), ∃ B : Ω → ℝ, Integrable B μ ∧
      ∀ u ∈ Set.Icc 0 T, ∀ ω, |-(∫ s in (0 : ℝ)..u, κ (u - s) * P ω s) + η ω u| ≤ B ω)
    (hη_int : ∀ t ∈ Set.Ici (0 : ℝ), Integrable (fun ω ↦ η ω t) μ)
    (hη_mean : ∀ t ∈ Set.Ici (0 : ℝ), ∫ ω, η ω t ∂μ = 0)
    (hκP_int : ∀ t ∈ Set.Ici (0 : ℝ),
      Integrable (fun p : Ω × ℝ ↦ κ (t - p.2) * P p.1 p.2)
        (μ.prod (volume.restrict (Set.Ioc 0 t)))) :
    IsMasterVolterraSol γ τ (fun t ↦ ∫ ω, P ω t ∂μ) := by
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (fun u ↦ ∫ ω, P ω u ∂μ)
      (-∫ s in (0 : ℝ)..t, γ * expCorrelator τ (t - s) * ∫ ω, P ω s ∂μ) (Set.Ici 0) t := by
    intro t ht
    obtain ⟨B, hB_int, hB_bound⟩ :=
      hB_loc (t + 1) (Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp ht]))
    simpa only [hκ] using master_expectation_hasDerivWithinAt ht (lt_add_one t)
      (fun u hu ↦ hP_meas u (Set.Icc_subset_Ici_self hu)) (hP_int t ht)
      (fun u hu ω ↦ hP_deriv u (Set.Icc_subset_Ici_self hu) ω)
      hB_int hB_bound (hη_int t ht) (hη_mean t ht) (hκP_int t ht)
  exact ⟨fun t ht ↦ (hderiv t ht).continuousWithinAt, hP0, hderiv⟩

private lemma hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t := by
  simpa [mul_comm] using (show HasDerivAt (fun s : ℝ ↦ c * s) c t from by
    simpa using (hasDerivAt_id t).const_mul c).exp

private lemma exp_neg_mul_expCorrelator {t s τ : ℝ} (hs : s ≤ t) :
    Real.exp (-t / τ) * Real.exp (s / τ) = expCorrelator τ (t - s) := by
  rw [expCorrelator_of_nonneg τ (sub_nonneg.mpr hs), ← Real.exp_add]; congr 1; ring

/-- **Equivalence of the Volterra equation (Eq. (9)) and the damped decay ODE (Eq. (10))**. -/
theorem isMasterVolterraSol_iff_isDampedDecayODEOn {γ τ : ℝ} (_ : 0 < τ) {S : ℝ → ℝ} :
    IsMasterVolterraSol γ τ S ↔ IsDampedDecayODEOn γ τ S := by
  constructor
  · rintro ⟨hS_cont, hS0, hS_deriv⟩
    let S' : ℝ → ℝ := fun t ↦ -∫ s in (0 : ℝ)..t, γ * expCorrelator τ (t - s) * S s
    refine ⟨S', hS_deriv, ?_, hS0, by simp [S']⟩
    let g : ℝ → ℝ := fun s ↦ γ * Real.exp (s / τ) * S s
    have hg_cont : ContinuousOn g (Set.Ici 0) :=
      (continuous_const.mul (by fun_prop)).continuousOn.mul hS_cont
    have hS'_eq : ∀ u ∈ Set.Ici (0 : ℝ), S' u = -Real.exp (-u / τ) * ∫ s in (0 : ℝ)..u, g s := by
      intro u hu
      have heq : Set.EqOn (fun s ↦ γ * expCorrelator τ (u - s) * S s)
          (fun s ↦ Real.exp (-u / τ) * g s) (Set.uIcc 0 u) := fun s hs ↦ by
        rw [Set.uIcc_of_le (mem_Ici.mp hu)] at hs; dsimp only [g]
        rw [← exp_neg_mul_expCorrelator hs.2]; ring
      simp only [S']; rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul,
        neg_mul]
    intro t ht
    have hI_int : IntervalIntegrable g volume 0 t :=
      (hg_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
    have hI_deriv : HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, g s) (g t) (Set.Ici 0) t := by
      rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
      · exact intervalIntegral.integral_hasDerivWithinAt_right hI_int
          (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
            (hg_cont.aestronglyMeasurable measurableSet_Ici)
            (Filter.mem_of_superset self_mem_nhdsWithin Ioi_subset_Ici_self))
          ((hg_cont 0 (le_refl (0 : ℝ))).mono Ioi_subset_Ici_self)
      · have hIci : Set.Ici (0 : ℝ) ∈ 𝓝 t := Ici_mem_nhds ht_pos
        exact (intervalIntegral.integral_hasDerivAt_right hI_int
          (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
            (hg_cont.aestronglyMeasurable measurableSet_Ici) hIci)
          ((hg_cont t ht).continuousAt hIci)).hasDerivWithinAt
    have hexp_deriv : HasDerivWithinAt (fun u ↦ -Real.exp (-u / τ))
        ((1 / τ) * Real.exp (-t / τ)) (Set.Ici 0) t :=
      (((hasDerivAt_exp_mul (-τ⁻¹) t).const_mul (-1)).hasDerivWithinAt.congr
        (fun u _ ↦ by ring_nf) (by ring_nf)).congr_deriv (by ring_nf)
    have hmul_val : (1 / τ) * Real.exp (-t / τ) * (∫ s in (0 : ℝ)..t, g s) +
        (-Real.exp (-t / τ)) * g t = -(1 / τ) * S' t - γ * S t := by
      rw [hS'_eq t ht]; dsimp only [g]
      calc _ = -(1 / τ) * (-Real.exp (-t / τ) * ∫ s in (0 : ℝ)..t, γ * Real.exp (s / τ) * S s) -
            γ * (Real.exp (-t / τ) * Real.exp (t / τ)) * S t := by ring
        _ = _ := by rw [exp_neg_mul_expCorrelator le_rfl, sub_self, expCorrelator_zero, mul_one]
    exact ((hexp_deriv.mul hI_deriv).congr_deriv hmul_val).congr
      (fun u hu ↦ hS'_eq u hu) (hS'_eq t ht)
  · rintro ⟨S', hS, hS', hS0, hS'0⟩
    have hS_cont : ContinuousOn S (Set.Ici 0) := fun t ht ↦ (hS t ht).continuousWithinAt
    have hS'_cont : ContinuousOn S' (Set.Ici 0) := fun t ht ↦ (hS' t ht).continuousWithinAt
    refine ⟨hS_cont, hS0, fun t ht ↦ ?_⟩
    let F : ℝ → ℝ := fun s ↦ Real.exp (s / τ) * S' s
    have hF_cont : ContinuousOn F (Set.Icc 0 t) :=
      ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (s / τ)).continuousOn).mul
        (hS'_cont.mono Set.Icc_subset_Ici_self)
    have hF_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt F (-γ * Real.exp (s / τ) * S s) s := fun s hs ↦ by
      have hd1 : HasDerivAt (fun r ↦ Real.exp (r / τ)) ((1 / τ) * Real.exp (s / τ)) s := by
        simpa [div_eq_mul_inv, mul_comm] using hasDerivAt_exp_mul τ⁻¹ s
      exact (hd1.mul ((hS' s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1))).congr_deriv (by ring)
    have hint : IntervalIntegrable (fun s ↦ -γ * Real.exp (s / τ) * S s) volume 0 t :=
      (((continuous_const.mul (by fun_prop : Continuous fun s : ℝ ↦
        Real.exp (s / τ))).continuousOn).mul
        (hS_cont.mono Set.Icc_subset_Ici_self)).intervalIntegrable_of_Icc ht
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hF_cont hF_deriv hint
    simp only [F, zero_div, Real.exp_zero, hS'0, mul_zero, sub_zero] at hftc
    have hS'_eq : S' t = -∫ s in (0 : ℝ)..t, γ * expCorrelator τ (t - s) * S s := by
      have hmul := congrArg (fun x ↦ Real.exp (-t / τ) * x) hftc
      have heq : Set.EqOn (fun s ↦ Real.exp (-t / τ) * (-γ * Real.exp (s / τ) * S s))
          (fun s ↦ -(γ * expCorrelator τ (t - s) * S s)) (Set.uIcc 0 t) := fun s hs ↦ by
        rw [Set.uIcc_of_le (mem_Ici.mp ht)] at hs; dsimp only
        rw [← exp_neg_mul_expCorrelator hs.2]; ring
      rw [← mul_assoc, exp_neg_mul_expCorrelator le_rfl, sub_self, expCorrelator_zero, one_mul,
        ← intervalIntegral.integral_const_mul, intervalIntegral.integral_congr heq,
        intervalIntegral.integral_neg] at hmul
      exact hmul.symm
    exact hS'_eq ▸ hS t ht

/-- Bridge to `PaperLib.Analysis.ODE.LinearScalar`: every solution of `IsDampedDecayODEOn`
is a $C^2$ solution on $(0, \infty)$ of
`ODE.secondOrderLinearOp (fun _ ↦ 1) (fun _ ↦ 1 / τ) (fun _ ↦ γ) S t = 0`. -/
theorem IsDampedDecayODEOn.isSecondOrderLinearSolOn {γ τ : ℝ} {S : ℝ → ℝ}
    (h : IsDampedDecayODEOn γ τ S) :
    ODE.IsSecondOrderLinearSolOn (fun _ ↦ 1) (fun _ ↦ 1 / τ) (fun _ ↦ γ) 0 (Set.Ioi 0) S := by
  rcases h with ⟨S', hS, hS', _, _⟩; rw [ODE.isSecondOrderLinearSolOn_iff]
  have hS_at : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt S (S' r) r :=
    fun r hr ↦ (hS r hr.le).hasDerivAt (Ici_mem_nhds hr)
  have hS'_at : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt S' (-(1 / τ) * S' r - γ * S r) r :=
    fun r hr ↦ (hS' r hr.le).hasDerivAt (Ici_mem_nhds hr)
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hnhds : Set.Ioi (0 : ℝ) ∈ 𝓝 t := Ioi_mem_nhds ht
    let L : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1
    have hS'_c1 : ContDiffAt ℝ (0 + 1 : ℕ) S' t := contDiffAt_succ_iff_hasFDerivAt.mpr
      ⟨fun r ↦ L (-(1 / τ) * S' r - γ * S r),
        ⟨Set.Ioi 0, hnhds, fun r hr ↦ (hS'_at r hr).hasFDerivAt⟩, by
        rw [Nat.cast_zero, contDiffAt_zero]
        exact ⟨Set.Ioi 0, hnhds, L.continuous.comp_continuousOn
          ((continuousOn_const.mul fun r hr ↦ (hS'_at r hr).continuousAt.continuousWithinAt).sub
            (continuousOn_const.mul fun r hr ↦ (hS_at r hr).continuousAt.continuousWithinAt))⟩⟩
    exact contDiffAt_succ_iff_hasFDerivAt.mpr
      ⟨fun r ↦ L (S' r), ⟨Set.Ioi 0, hnhds, fun r hr ↦ (hS_at r hr).hasFDerivAt⟩,
        L.contDiff.contDiffAt.comp t hS'_c1⟩
  · have hderiv_eq : deriv S =ᶠ[𝓝 t] S' :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun r hr ↦ (hS_at r hr).deriv
    have h2 : iteratedDeriv 2 S t = -(1 / τ) * S' t - γ * S t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_eq.deriv_eq]; exact (hS'_at t ht).deriv
    simp only [ODE.secondOrderLinearOp_apply, Pi.zero_apply, one_mul, h2, hderiv_eq.eq_of_nhds]
    ring

/-- Converse helper: a globally $C^2$ solution of the homogeneous damped-oscillator operator
with $S(0) = 1$ and $S'(0) = 0$ satisfies `IsDampedDecayODEOn`. -/
theorem isDampedDecayODEOn_of_contDiff {γ τ : ℝ} {S : ℝ → ℝ} (hcont : ContDiff ℝ 2 S)
    (hode : ∀ t ∈ Set.Ici (0 : ℝ),
      ODE.secondOrderLinearOp (fun _ ↦ 1) (fun _ ↦ 1 / τ) (fun _ ↦ γ) S t = 0)
    (h0 : S 0 = 1) (hd0 : deriv S 0 = 0) : IsDampedDecayODEOn γ τ S := by
  have hd1 : Differentiable ℝ (deriv S) :=
    ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hcont).2.2.differentiable (by norm_num)
  refine ⟨deriv S, fun t _ ↦ (hcont.differentiable (by norm_num) t).hasDerivAt.hasDerivWithinAt,
    fun t ht ↦ ?_, h0, hd0⟩
  have hderiv2 : HasDerivAt (deriv S) (iteratedDeriv 2 S t) t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hd1 t).hasDerivAt
  have hlin := hode t ht
  simp only [ODE.secondOrderLinearOp_apply, one_mul] at hlin
  exact (show iteratedDeriv 2 S t = -(1 / τ) * deriv S t - γ * S t by linarith ▸
    hderiv2).hasDerivWithinAt

/-- **Joint Non-Vacuity Stochastic Witness** on a fair Bernoulli space `Bool` with `γ = 2 / 9`,
`τ = 1`, and `κ u = γ * expCorrelator τ u`. -/
theorem exists_stochastic_master_witness :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (P η : Bool → ℝ → ℝ)
      (γ τ : ℝ) (κ : ℝ → ℝ), 0 < γ ∧ 0 < τ ∧ (∀ u, κ u = γ * expCorrelator τ u) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∫ ω, η ω t ∂μ = 0) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), 0 < ProbabilityTheory.variance (fun ω ↦ η ω t) μ) ∧
      (∀ t ∈ Set.Ioi (0 : ℝ), P true t ≠ P false t) ∧ (∫ ω, P ω 0 ∂μ = 1) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ ω, HasDerivWithinAt (P ω)
        (-(∫ s in (0 : ℝ)..t, κ (t - s) * P ω s) + η ω t) (Set.Ici 0) t) ∧
      IsMasterVolterraSol γ τ (fun t ↦ ∫ ω, P ω t ∂μ) ∧
      IsDampedDecayODEOn γ τ (fun t ↦ ∫ ω, P ω t ∂μ) := by
  let p : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  let μ : Measure Bool := ProbabilityTheory.bernoulliMeasure true false p
  have hμ : IsProbabilityMeasure μ := inferInstance
  let γ : ℝ := 2 / 9; let τ : ℝ := 1; let κ : ℝ → ℝ := fun u ↦ γ * expCorrelator τ u
  let S₀ : ℝ → ℝ := fun t ↦ 2 * Real.exp ((-1 / 3 : ℝ) * t) - Real.exp ((-2 / 3 : ℝ) * t)
  let S₀' : ℝ → ℝ := fun t ↦
    (-2 / 3 : ℝ) * Real.exp ((-1 / 3 : ℝ) * t) + (2 / 3 : ℝ) * Real.exp ((-2 / 3 : ℝ) * t)
  let sign : Bool → ℝ := fun ω ↦ cond ω 1 (-1)
  let P : Bool → ℝ → ℝ := fun ω t ↦ S₀ t + sign ω * t
  let η₀ : ℝ → ℝ := fun t ↦ 1 + ∫ s in (0 : ℝ)..t, κ (t - s) * s
  let η : Bool → ℝ → ℝ := fun ω t ↦ sign ω * η₀ t
  have hS₀_cont : Continuous S₀ := by simp only [S₀]; fun_prop
  have hS₀_d1 : ∀ r : ℝ, HasDerivAt S₀ (S₀' r) r := fun r ↦
    (((hasDerivAt_exp_mul (-1 / 3) r).const_mul 2).sub
      (hasDerivAt_exp_mul (-2 / 3) r)).congr_deriv (by simp only [S₀']; ring)
  have hS₀_zero : S₀ 0 = 1 := by simp [S₀]; norm_num
  have hS₀_volt : IsMasterVolterraSol γ τ S₀ :=
    (isMasterVolterraSol_iff_isDampedDecayODEOn (by norm_num : 0 < τ)).mpr
      ⟨S₀', fun t _ ↦ (hS₀_d1 t).hasDerivWithinAt, fun t _ ↦
        ((((hasDerivAt_exp_mul (-1 / 3) t).const_mul (-2 / 3)).add
          ((hasDerivAt_exp_mul (-2 / 3) t).const_mul (2 / 3))).congr_deriv
            (by simp only [S₀', S₀, τ, γ]; ring)).hasDerivWithinAt,
        hS₀_zero, by simp [S₀']; norm_num⟩
  have hint_bool : ∀ f : Bool → ℝ, ∫ ω, f ω ∂μ = (1 / 2) * f true + (1 / 2) * f false := fun f ↦ by
    rw [show μ = ProbabilityTheory.bernoulliMeasure true false p from rfl,
      ProbabilityTheory.integral_bernoulliMeasure]
    simp only [smul_eq_mul, p]; norm_num
  have hP_exp : ∀ t, ∫ ω, P ω t ∂μ = S₀ t := fun t ↦ by rw [hint_bool]; simp [P, sign]; ring
  have hη_mean : ∀ t, ∫ ω, η ω t ∂μ = 0 := fun t ↦ by rw [hint_bool]; simp [η, sign]
  have hκ_cont : Continuous κ := continuous_const.mul (continuous_expCorrelator τ)
  have hP_deriv_eq : ∀ t ∈ Set.Ici (0 : ℝ), ∀ ω,
      -(∫ s in (0 : ℝ)..t, κ (t - s) * P ω s) + η ω t = S₀' t + sign ω := fun t ht ω ↦ by
    have hS'_val : (-∫ s in (0 : ℝ)..t, γ * expCorrelator τ (t - s) * S₀ s) = S₀' t :=
      ((hS₀_volt.2.2 t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)).symm.trans
        ((hS₀_d1 t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht))
    have hc1 : Continuous fun s : ℝ ↦ κ (t - s) * S₀ s :=
      (hκ_cont.comp (continuous_const.sub continuous_id)).mul hS₀_cont
    have hc2 : Continuous fun s : ℝ ↦ κ (t - s) * s :=
      (hκ_cont.comp (continuous_const.sub continuous_id)).mul continuous_id
    have hsplit : (∫ s in (0 : ℝ)..t, κ (t - s) * P ω s) =
        (∫ s in (0 : ℝ)..t, κ (t - s) * S₀ s) + sign ω * ∫ s in (0 : ℝ)..t, κ (t - s) * s := by
      rw [show (fun s ↦ κ (t - s) * P ω s) = fun s ↦ κ (t - s) * S₀ s + sign ω * (κ (t - s) * s)
          from funext fun s ↦ by simp only [P]; ring,
        intervalIntegral.integral_add (hc1.intervalIntegrable (μ := volume) 0 t)
          ((hc2.const_mul (sign ω)).intervalIntegrable (μ := volume) 0 t),
        intervalIntegral.integral_const_mul]
    rw [hsplit]; dsimp only [η, η₀, κ] at hS'_val ⊢; linarith [hS'_val]
  have hP_deriv : ∀ t ∈ Set.Ici (0 : ℝ), ∀ ω, HasDerivWithinAt (P ω)
      (-(∫ s in (0 : ℝ)..t, κ (t - s) * P ω s) + η ω t) (Set.Ici 0) t := fun t ht ω ↦ by
    rw [hP_deriv_eq t ht ω]
    simpa [P] using ((hS₀_d1 t).fun_add ((hasDerivAt_id t).const_mul (sign ω))).hasDerivWithinAt
      (s := Set.Ici 0)
  have hB_loc : ∀ T ∈ Set.Ici (0 : ℝ), ∃ B : Bool → ℝ, Integrable B μ ∧
      ∀ u ∈ Set.Icc 0 T, ∀ ω, |-(∫ s in (0 : ℝ)..u, κ (u - s) * P ω s) + η ω u| ≤ B ω := by
    refine fun _ _ ↦ ⟨fun _ ↦ 7 / 3, integrable_const _, fun u hu ω ↦ ?_⟩
    rw [hP_deriv_eq u hu.1 ω]
    have h1 := Real.exp_le_one_iff.mpr (by linarith [hu.1] : (-1 / 3 : ℝ) * u ≤ 0)
    have h2 := Real.exp_le_one_iff.mpr (by linarith [hu.1] : (-2 / 3 : ℝ) * u ≤ 0)
    have hS' : |S₀' u| ≤ 4 / 3 := by
      rw [abs_le]; constructor <;> dsimp only [S₀'] <;>
        linarith [(Real.exp_pos ((-1 / 3 : ℝ) * u)).le, (Real.exp_pos ((-2 / 3 : ℝ) * u)).le]
    exact (abs_add_le _ _).trans (by cases ω <;> simp [sign] <;> linarith)
  have hκP_int : ∀ t ∈ Set.Ici (0 : ℝ),
      Integrable (fun p : Bool × ℝ ↦ κ (t - p.2) * P p.1 p.2)
        (μ.prod (volume.restrict (Set.Ioc 0 t))) := fun t _ ↦ by
    have hc : Continuous fun p : Bool × ℝ ↦ κ (t - p.2) * P p.1 p.2 :=
      (hκ_cont.comp (continuous_const.sub continuous_snd)).mul
        ((hS₀_cont.comp continuous_snd).add
          ((continuous_of_discreteTopology (f := sign)).comp continuous_fst |>.mul
            continuous_snd))
    rw [integrable_prod_iff hc.aestronglyMeasurable]
    exact ⟨.of_forall fun ω ↦
        (hc.comp (continuous_const.prodMk continuous_id)).integrableOn_Ioc,
      integrable_bernoulliMeasure true false p _⟩
  have hVolt := master_expectation_isMasterVolterraSol (P := P) (η := η) (κ := κ)
    (fun _ ↦ rfl) (by rw [hP_exp 0, hS₀_zero])
    (fun _ _ ↦ Measurable.aestronglyMeasurable (by measurability))
    (fun _ _ ↦ integrable_bernoulliMeasure true false p _) hP_deriv hB_loc
    (fun _ _ ↦ integrable_bernoulliMeasure true false p _) (fun t _ ↦ hη_mean t) hκP_int
  refine ⟨μ, hμ, P, η, γ, τ, κ, by norm_num, by norm_num, fun _ ↦ rfl, fun t _ ↦ hη_mean t,
    fun t ht ↦ ?_, fun t ht heq ↦ ?_, by rw [hP_exp 0, hS₀_zero], hP_deriv, hVolt,
    (isMasterVolterraSol_iff_isDampedDecayODEOn (by norm_num : 0 < τ)).mp hVolt⟩
  · rw [ProbabilityTheory.variance_of_integral_eq_zero
      (Measurable.aemeasurable (by measurability)) (hη_mean t), hint_bool]
    have hη₀_ge : 1 ≤ η₀ t := by
      have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, κ (t - s) * s :=
        intervalIntegral.integral_nonneg (mem_Ici.mp ht) fun s hs ↦
          mul_nonneg (mul_nonneg (by norm_num) (expCorrelator_nonneg τ _)) hs.1
      dsimp only [η₀]; linarith
    simp only [η, sign, Bool.cond_true, Bool.cond_false]; nlinarith
  · have : S₀ t + 1 * t = S₀ t + (-1) * t := by simpa [P, sign] using heq
    linarith [mem_Ioi.mp ht]

end Papers.arxiv_2205_13889

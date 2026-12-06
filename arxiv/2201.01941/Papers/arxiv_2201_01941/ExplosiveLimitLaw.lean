module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Azam Imomov, "On conditioned limit
   structure of the Markov branching process without finite second moment", arXiv:2201.01941v1,
   https://arxiv.org/abs/2201.01941. Original paper copyright (c) 2021 Imomov A.A, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2201_01941.MarkovQProcess
public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power
public import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.IntegralCharFun
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Moments.ComplexMGF
import TauCeti.Analysis.CompletelyMonotone.Power
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Moments.ComplexMGF
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Explosive MQP Limiting Law, Laplace Continuity, Erlang Specialization, and Benchmarks

This module builds the measure-theoretic, Laplace-analytic, and benchmark infrastructure for
Theorem 21 of Azam A. Imomov's paper *"On conditioned limit structure of the Markov Branching
Process without finite second moment"* (`arXiv:2201.01941v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2201_01941.isContinuousCompletelyMonotoneOnIoi_explosiveLaplace`,
  `Papers.arxiv_2201_01941.representsLaplace_mqpExplosiveLimitMeasure`,
  `Papers.arxiv_2201_01941.isProbabilityMeasure_mqpExplosiveLimitMeasure`,
  `Papers.arxiv_2201_01941.isProbabilityMeasure_map_mqpExplosiveLimitMeasure`,
  `Papers.arxiv_2201_01941.integral_exp_neg_mul_mqpExplosiveLimitCDF`.
- `Papers.arxiv_2201_01941.nullSingletonClass_map_mqpExplosiveLimitMeasure`,
  `Papers.arxiv_2201_01941.nullSingletonClass_mqpExplosiveLimitMeasure`,
  `Papers.arxiv_2201_01941.noAtoms_map_mqpExplosiveLimitMeasure`,
  `Papers.arxiv_2201_01941.noAtoms_mqpExplosiveLimitMeasure`,
  `Papers.arxiv_2201_01941.continuous_mqpExplosiveLimitCDF`.
- `Papers.arxiv_2201_01941.tendsto_cdf_of_tendsto_laplaceTransform`,
  `Papers.arxiv_2201_01941.tendsto_measureReal_Iio_of_tendsto_laplaceTransform`.
- `Papers.arxiv_2201_01941.map_mqpExplosiveLimitMeasure_one_eq_gammaMeasure`,
  `Papers.arxiv_2201_01941.mqpExplosiveLimitCDF_one_eq_erlang`,
  `Papers.arxiv_2201_01941.hasCriticalRegularVariation_powerLawCriticalMBPRates`.

## Source correspondence

- `main.tex` (`arXiv:2201.01941v1`), Section 4.2 / Theorem 21:
  - Explosive Laplace law $G(x)$ (`mqpExplosiveLimitMeasure`, `mqpExplosiveLimitCDF`):
    `isContinuousCompletelyMonotoneOnIoi_explosiveLaplace`,
    `representsLaplace_mqpExplosiveLimitMeasure`, `integral_exp_neg_mul_mqpExplosiveLimitCDF`,
    `nullSingletonClass_map_mqpExplosiveLimitMeasure`, `continuous_mqpExplosiveLimitCDF`.
  - Laplace continuity on $\mathbb{R}_{\ge 0}$: `tendsto_cdf_of_tendsto_laplaceTransform`,
    `tendsto_measureReal_Iio_of_tendsto_laplaceTransform`.
  - First-order Erlang specialization at $\nu = 1$:
    `map_mqpExplosiveLimitMeasure_one_eq_gammaMeasure`, `mqpExplosiveLimitCDF_one_eq_erlang`.
  - Heavy-tailed regular-variation benchmark:
    `hasCriticalRegularVariation_powerLawCriticalMBPRates`.

-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2201_01941

/-! ### 1. Hausdorff–Bernstein–Widder representation of the explosive limit law -/

private lemma one_add_rpow_pos {θ ν : ℝ} (hθ : 0 ≤ θ) : 0 < 1 + θ ^ ν := by
  have hpow : 0 ≤ θ ^ ν := Real.rpow_nonneg hθ ν
  linarith

private lemma measurable_coe_nnreal : Measurable (Subtype.val : ℝ≥0 → ℝ) :=
  continuous_subtype_val.measurable

/-- For $0 < \nu \le 1$, the Laplace kernel $\theta \mapsto (1 + \theta^\nu)^{-(1 + 1/\nu)}$ is
continuous on $[0, \infty)$ and completely monotone on $(0, \infty)$. -/
theorem isContinuousCompletelyMonotoneOnIoi_explosiveLaplace {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi
      (fun θ : ℝ ↦ (1 + θ ^ ν) ^ (-(1 + 1 / ν))) := by
  have hcm_add : TauCeti.IsCompletelyMonotone (fun t : ℝ ↦ (t + 1) ^ (-(1 + 1 / ν))) :=
    (TauCeti.isCompletelyMonotoneOnIoi_rpow_neg
      (by positivity : 0 ≤ 1 + 1 / ν)).isCompletelyMonotone_comp_add_const zero_lt_one
  have hccm_add :
      TauCeti.IsContinuousCompletelyMonotoneOnIoi (fun t : ℝ ↦ (1 + t) ^ (-(1 + 1 / ν))) :=
    (TauCeti.IsContinuousCompletelyMonotoneOnIoi.of_isCompletelyMonotone hcm_add).congr
      fun t _ ↦ by rw [add_comm]
  exact hccm_add.comp_isBernsteinFunction (TauCeti.isBernsteinFunction_rpow hν0.le hν1)

/-- Hausdorff–Bernstein–Widder representation: `mqpExplosiveLimitMeasure ν` represents the
Laplace transform $\theta \mapsto (1 + \theta^\nu)^{-(1 + 1/\nu)}$ for $0 < \nu \le 1$. -/
theorem representsLaplace_mqpExplosiveLimitMeasure {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) :
    TauCeti.RepresentsLaplace (mqpExplosiveLimitMeasure ν)
      (fun θ : ℝ ↦ (1 + θ ^ ν) ^ (-(1 + 1 / ν))) := by
  rw [mqpExplosiveLimitMeasure_def]
  exact TauCeti.representsLaplace_bernsteinMeasure
    (isContinuousCompletelyMonotoneOnIoi_explosiveLaplace hν0 hν1)

/-- For $0 < \nu \le 1$, `mqpExplosiveLimitMeasure ν` is a probability measure on
$\mathbb{R}_{\ge 0}$. -/
theorem isProbabilityMeasure_mqpExplosiveLimitMeasure {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) :
    IsProbabilityMeasure (mqpExplosiveLimitMeasure ν) := by
  rw [mqpExplosiveLimitMeasure_def]
  refine TauCeti.isProbabilityMeasure_bernsteinMeasure
    (isContinuousCompletelyMonotoneOnIoi_explosiveLaplace hν0 hν1) ?_
  rw [Real.zero_rpow hν0.ne', add_zero, Real.one_rpow]

/-- For $0 < \nu \le 1$, the pushforward `(mqpExplosiveLimitMeasure ν).map Subtype.val` is a
probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_map_mqpExplosiveLimitMeasure {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) :
    IsProbabilityMeasure ((mqpExplosiveLimitMeasure ν).map (Subtype.val : ℝ≥0 → ℝ)) := by
  have := isProbabilityMeasure_mqpExplosiveLimitMeasure hν0 hν1
  exact (Measure.isProbabilityMeasure_map_iff measurable_coe_nnreal.aemeasurable).mpr this

/-- Properties of the explosive limit CDF $G(x)$ (`mqpExplosiveLimitCDF ν`) for $0 < \nu \le 1$:
its Lebesgue–Stieltjes measure is `(mqpExplosiveLimitMeasure ν).map Subtype.val`, $G(x) = 0$ for
$x < 0$, and $\int_{[0, \infty)} e^{-\theta x}\,dG(x) = \frac{1}{(1 + \theta^\nu)^{1 + 1/\nu}}$
for all $\theta \ge 0$. -/
theorem integral_exp_neg_mul_mqpExplosiveLimitCDF {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) :
    (mqpExplosiveLimitCDF ν).measure = (mqpExplosiveLimitMeasure ν).map (Subtype.val : ℝ≥0 → ℝ) ∧
    (∀ x < 0, mqpExplosiveLimitCDF ν x = 0) ∧
    ∀ θ ≥ 0, ∫ x in Ici (0 : ℝ), Real.exp (-θ * x) ∂(mqpExplosiveLimitCDF ν).measure =
      1 / (1 + θ ^ ν) ^ (1 + 1 / ν) := by
  have hprob := isProbabilityMeasure_map_mqpExplosiveLimitMeasure hν0 hν1
  have hmeas_eq : (mqpExplosiveLimitCDF ν).measure =
      (mqpExplosiveLimitMeasure ν).map (Subtype.val : ℝ≥0 → ℝ) := by
    rw [mqpExplosiveLimitCDF_def]
    exact ProbabilityTheory.measure_cdf
      ((mqpExplosiveLimitMeasure ν).map (Subtype.val : ℝ≥0 → ℝ))
  have hzero : ∀ x < 0, mqpExplosiveLimitCDF ν x = 0 := fun x hx ↦ by
    rw [mqpExplosiveLimitCDF_def, cdf_eq_real]
    have hpre : (fun y : ℝ≥0 ↦ (y : ℝ)) ⁻¹' Iic x = ∅ := by
      ext y; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact hx.trans_le (NNReal.coe_nonneg y)
    have hmap : ((mqpExplosiveLimitMeasure ν).map (Subtype.val : ℝ≥0 → ℝ)) (Iic x) =
        (mqpExplosiveLimitMeasure ν) ((fun y : ℝ≥0 ↦ (y : ℝ)) ⁻¹' Iic x) :=
      Measure.map_apply measurable_coe_nnreal measurableSet_Iic
    rw [measureReal_def, hmap, hpre, measure_empty, ENNReal.toReal_zero]
  refine ⟨hmeas_eq, hzero, fun θ hθ ↦ ?_⟩
  rw [hmeas_eq]
  have hmeas_int : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (-θ * x))
      ((mqpExplosiveLimitMeasure ν).map (Subtype.val : ℝ≥0 → ℝ)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hset_int : ∫ x in Ici (0 : ℝ), Real.exp (-θ * x)
        ∂((mqpExplosiveLimitMeasure ν).map (Subtype.val : ℝ≥0 → ℝ)) =
      ∫ y in (fun z : ℝ≥0 ↦ (z : ℝ)) ⁻¹' Ici (0 : ℝ), Real.exp (-θ * (y : ℝ))
        ∂mqpExplosiveLimitMeasure ν :=
    MeasureTheory.setIntegral_map measurableSet_Ici hmeas_int measurable_coe_nnreal.aemeasurable
  have hpre_ici : (fun y : ℝ≥0 ↦ (y : ℝ)) ⁻¹' Ici (0 : ℝ) = univ := by
    ext y; simp
  rw [hset_int, hpre_ici, setIntegral_univ]
  have hlap := (representsLaplace_mqpExplosiveLimitMeasure hν0 hν1).eq_laplaceTransform hθ
  rw [TauCeti.laplaceTransform_apply] at hlap
  have hint_eq : ∫ x : ℝ≥0, Real.exp (-θ * (x : ℝ)) ∂mqpExplosiveLimitMeasure ν =
      ∫ x : ℝ≥0, Real.exp (-(θ * (x : ℝ))) ∂mqpExplosiveLimitMeasure ν :=
    integral_congr_ae (ae_of_all _ fun x ↦ by ring_nf)
  rw [hint_eq, ← hlap, Real.rpow_neg (one_add_rpow_pos hθ).le, one_div]
  simp only [one_div]

/-! ### 2. Atomlessness and continuity of the explosive limit CDF -/

private noncomputable def explosiveCharExt (ν : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(1 + 1 / ν : ℂ) * Complex.log (1 + Complex.exp ((ν : ℂ) * Complex.log z)))

private lemma cpow_rpow_re_pos {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) {z : ℂ} (hz : 0 < z.re) :
    0 < (Complex.exp ((ν : ℂ) * Complex.log z)).re := by
  have harg : |z.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have hν_arg : ν * z.arg ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    obtain ⟨h1, h2⟩ := abs_lt.mp harg
    refine ⟨?_, ?_⟩ <;> nlinarith [Real.pi_pos]
  rw [Complex.exp_re]
  have hre_eq : ((ν : ℂ) * Complex.log z).re = ν * Real.log ‖z‖ := by simp [Complex.log_re]
  have him_eq : ((ν : ℂ) * Complex.log z).im = ν * z.arg := by simp [Complex.log_im]
  rw [hre_eq, him_eq]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo hν_arg)

private lemma cpow_rpow_re_nonneg_of_re_nonneg {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) {z : ℂ}
    (hz : 0 ≤ z.re) :
    0 ≤ (Complex.exp ((ν : ℂ) * Complex.log z)).re := by
  have harg : |z.arg| ≤ Real.pi / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr hz
  have hν_arg : ν * z.arg ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    obtain ⟨h1, h2⟩ := abs_le.mp harg
    refine ⟨?_, ?_⟩ <;> nlinarith [Real.pi_pos]
  rw [Complex.exp_re]
  have him_eq : ((ν : ℂ) * Complex.log z).im = ν * z.arg := by simp [Complex.log_im]
  rw [him_eq]
  exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc hν_arg)

private lemma one_add_exp_rpow_mem_slitPlane {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) {z : ℂ}
    (hz : 0 < z.re) :
    1 + Complex.exp ((ν : ℂ) * Complex.log z) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; left
  have hre := cpow_rpow_re_pos hν0 hν1 hz
  simp only [Complex.add_re, Complex.one_re]; linarith

private lemma one_add_exp_rpow_mem_slitPlane_of_re_nonneg {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1)
    {z : ℂ} (hz : 0 ≤ z.re) :
    1 + Complex.exp ((ν : ℂ) * Complex.log z) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; left
  have hre := cpow_rpow_re_nonneg_of_re_nonneg hν0 hν1 hz
  simp only [Complex.add_re, Complex.one_re]; linarith

private lemma analyticOnNhd_explosiveCharExt {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) :
    AnalyticOnNhd ℂ (explosiveCharExt ν) {z : ℂ | 0 < z.re} := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd ?_ hopen
  have hlog_z : DifferentiableOn ℂ Complex.log {z : ℂ | 0 < z.re} :=
    fun z hz ↦ (Complex.differentiableAt_log
      (Complex.mem_slitPlane_iff.mpr (Or.inl hz))).differentiableWithinAt
  have hinner : DifferentiableOn ℂ (fun z : ℂ ↦ 1 + Complex.exp ((ν : ℂ) * Complex.log z))
      {z : ℂ | 0 < z.re} :=
    (differentiableOn_const 1).add ((hlog_z.const_mul (ν : ℂ)).cexp)
  have hlog_inner : DifferentiableOn ℂ
      (fun z : ℂ ↦ Complex.log (1 + Complex.exp ((ν : ℂ) * Complex.log z)))
      {z : ℂ | 0 < z.re} :=
    hinner.clog (fun z hz ↦ one_add_exp_rpow_mem_slitPlane hν0 hν1 hz)
  exact (hlog_inner.const_mul (-(1 + 1 / ν : ℂ))).cexp

private lemma explosiveCharExt_ofReal {ν t : ℝ} (ht : 0 < t) :
    explosiveCharExt ν (t : ℂ) = (((1 + t ^ ν) ^ (-(1 + 1 / ν)) : ℝ) : ℂ) := by
  have h1 : (1 : ℝ) + t ^ ν ≠ 0 := (one_add_rpow_pos ht.le).ne'
  rw [explosiveCharExt, ← Complex.ofReal_log ht.le]
  have hexp : Complex.exp ((ν : ℂ) * (Real.log t : ℂ)) = ((t ^ ν : ℝ) : ℂ) := by
    rw [Real.rpow_def_of_pos ht, ← Complex.ofReal_mul, Complex.ofReal_exp, mul_comm]
  rw [hexp, show (1 : ℂ) + ((t ^ ν : ℝ) : ℂ) = ((1 + t ^ ν : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_log (one_add_rpow_pos ht.le).le,
    Complex.ofReal_cpow (one_add_rpow_pos ht.le).le,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h1),
    ← Complex.ofReal_log (by positivity)]
  congr 1; push_cast; ring

private lemma ae_nonneg_map_explosive {ν : ℝ} :
    ∀ᵐ x ∂((mqpExplosiveLimitMeasure ν).map (Subtype.val : ℝ≥0 → ℝ)), 0 ≤ x := by
  rw [ae_iff]
  have heq : {x : ℝ | ¬ 0 ≤ x} = Iio 0 := by ext x; simp
  have hmap : ((mqpExplosiveLimitMeasure ν).map (Subtype.val : ℝ≥0 → ℝ)) (Iio 0) =
      (mqpExplosiveLimitMeasure ν) ((fun y : ℝ≥0 ↦ (y : ℝ)) ⁻¹' Iio 0) :=
    Measure.map_apply measurable_coe_nnreal measurableSet_Iio
  have hpre : (fun y : ℝ≥0 ↦ (y : ℝ)) ⁻¹' Iio 0 = ∅ := by
    ext y; simp
  rw [heq, hmap, hpre, measure_empty]

private lemma complexMGF_neg_map_eq_explosiveCharExt {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1)
    {z : ℂ} (hz : 0 < z.re) :
    complexMGF (fun x : ℝ ↦ -x)
      ((mqpExplosiveLimitMeasure ν).map (Subtype.val : ℝ≥0 → ℝ)) z = explosiveCharExt ν z := by
  let μR := (mqpExplosiveLimitMeasure ν).map (Subtype.val : ℝ≥0 → ℝ)
  have hprob : IsProbabilityMeasure μR :=
    isProbabilityMeasure_map_mqpExplosiveLimitMeasure hν0 hν1
  have hneg_pos : ∀ᵐ x ∂μR, 0 ≤ x := ae_nonneg_map_explosive
  have hsub : Ioi (0 : ℝ) ⊆ integrableExpSet (fun x : ℝ ↦ -x) μR := fun t ht ↦ by
    rw [integrableExpSet, mem_ofPred_eq]
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (Real.continuous_exp.comp (continuous_const.mul continuous_neg)).aestronglyMeasurable ?_
    filter_upwards [hneg_pos] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos ht.out.le (neg_nonpos.mpr hx)
  have hmgf : ∀ t ∈ Ioi (0 : ℝ),
      explosiveCharExt ν (t : ℂ) = mgf (fun x : ℝ ↦ -x) μR t := fun t ht ↦ by
    rw [explosiveCharExt_ofReal ht]
    have hlap :=
      (representsLaplace_mqpExplosiveLimitMeasure hν0 hν1).eq_laplaceTransform ht.out.le
    rw [TauCeti.laplaceTransform_apply] at hlap
    have hint_map : ∫ x : ℝ, Real.exp (t * -x) ∂μR =
        ∫ x : ℝ≥0, Real.exp (t * -(x : ℝ)) ∂mqpExplosiveLimitMeasure ν :=
      integral_map measurable_coe_nnreal.aemeasurable
        (Real.continuous_exp.comp (continuous_const.mul continuous_neg)).aestronglyMeasurable
    have hcongr : ∫ x : ℝ≥0, Real.exp (t * -(x : ℝ)) ∂mqpExplosiveLimitMeasure ν =
        ∫ x : ℝ≥0, Real.exp (-(t * (x : ℝ))) ∂mqpExplosiveLimitMeasure ν :=
      integral_congr_ae (ae_of_all _ fun x ↦ by ring_nf)
    rw [mgf, hint_map, hcongr, ← hlap]
  have hcont_eq := TauCeti.eqOn_complexMGF_of_eqOn_mgf isOpen_Ioi (convex_Ioi 0) hsub
    (analyticOnNhd_explosiveCharExt hν0 hν1) hmgf
  exact hcont_eq hz

private lemma continuousAt_explosiveCharExt_of_ne_zero {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1)
    {z : ℂ} (hz : 0 ≤ z.re) (hz_ne : z ≠ 0) :
    ContinuousAt (explosiveCharExt ν) z := by
  have hz_slit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (by
    rcases eq_or_lt_of_le hz with h0 | hpos
    · right; intro him; exact hz_ne (Complex.ext h0.symm him)
    · left; exact hpos)
  have hlog_z : DifferentiableAt ℂ Complex.log z := Complex.differentiableAt_log hz_slit
  have hinner : DifferentiableAt ℂ
      (fun w : ℂ ↦ 1 + Complex.exp ((ν : ℂ) * Complex.log w)) z :=
    (differentiableAt_const 1).add ((hlog_z.const_mul (ν : ℂ)).cexp)
  have hlog_inner : DifferentiableAt ℂ
      (fun w : ℂ ↦ Complex.log (1 + Complex.exp ((ν : ℂ) * Complex.log w))) z :=
    hinner.clog (one_add_exp_rpow_mem_slitPlane_of_re_nonneg hν0 hν1 hz)
  exact ((hlog_inner.const_mul (-(1 + 1 / ν : ℂ))).cexp).continuousAt

private lemma charFun_map_mqpExplosiveLimitMeasure_ne_zero {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1)
    {t : ℝ} (ht : t ≠ 0) :
    charFun ((mqpExplosiveLimitMeasure ν).map (Subtype.val : ℝ≥0 → ℝ)) t =
      explosiveCharExt ν (-(t : ℂ) * Complex.I) := by
  let μR := (mqpExplosiveLimitMeasure ν).map (Subtype.val : ℝ≥0 → ℝ)
  have hprob : IsProbabilityMeasure μR :=
    isProbabilityMeasure_map_mqpExplosiveLimitMeasure hν0 hν1
  have hneg_pos : ∀ᵐ x ∂μR, 0 ≤ x := ae_nonneg_map_explosive
  have hlhs_cont : ContinuousOn (fun z : ℂ ↦ complexMGF (fun x : ℝ ↦ -x) μR z)
      {z : ℂ | 0 ≤ z.re} := by
    have hcont_left := TauCeti.continuousOn_complexMGF_of_nonneg (X := id) (μ := μR)
      measurable_id.aemeasurable hneg_pos
    have heq_neg : (fun z : ℂ ↦ complexMGF (fun x : ℝ ↦ -x) μR z) =
        fun z : ℂ ↦ complexMGF id μR (-z) := by
      ext z; simp [complexMGF, mul_neg, neg_mul]
    rw [heq_neg]
    refine hcont_left.comp continuous_neg.continuousOn fun z hz ↦ ?_
    simpa [Complex.neg_re] using hz
  let seq : ℕ → ℂ := fun n ↦ (((1 / ((n : ℝ) + 1) : ℝ)) : ℂ) + (-(t : ℂ) * Complex.I)
  have hseq_re : ∀ n : ℕ, 0 < (seq n).re := fun n ↦ by
    have hre : (seq n).re = 1 / ((n : ℝ) + 1) := by
      rw [show seq n = (((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) + (-(t : ℂ) * Complex.I) from rfl,
        Complex.add_re, Complex.ofReal_re]
      simp
    rw [hre]
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact one_div_pos.mpr hn
  have hseq_lim : Tendsto seq atTop (𝓝 (-(t : ℂ) * Complex.I)) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [seq] using hinv.add tendsto_const_nhds
  have hlhs_lim : Tendsto (fun n : ℕ ↦ complexMGF (fun x : ℝ ↦ -x) μR (seq n))
      atTop (𝓝 (complexMGF (fun x : ℝ ↦ -x) μR (-(t : ℂ) * Complex.I))) := by
    refine (hlhs_cont (-(t : ℂ) * Complex.I) (by simp)).tendsto.comp ?_
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim ?_
    exact Eventually.of_forall fun n ↦ (hseq_re n).le
  have hz_ne : -(t : ℂ) * Complex.I ≠ 0 := by simp [ht]
  have hrhs_lim : Tendsto (fun n : ℕ ↦ explosiveCharExt ν (seq n))
      atTop (𝓝 (explosiveCharExt ν (-(t : ℂ) * Complex.I))) :=
    (continuousAt_explosiveCharExt_of_ne_zero hν0 hν1 (by simp) hz_ne).tendsto.comp hseq_lim
  have heq_fun : (fun n : ℕ ↦ complexMGF (fun x : ℝ ↦ -x) μR (seq n)) =
      fun n : ℕ ↦ explosiveCharExt ν (seq n) := by
    ext n; exact complexMGF_neg_map_eq_explosiveCharExt hν0 hν1 (hseq_re n)
  have heq_lim := tendsto_nhds_unique (heq_fun ▸ hlhs_lim) hrhs_lim
  have hchar : complexMGF (fun x : ℝ ↦ -x) μR (-(t : ℂ) * Complex.I) = charFun μR t := by
    have heq_neg : complexMGF (fun x : ℝ ↦ -x) μR (-(t : ℂ) * Complex.I) =
        complexMGF id μR ((t : ℂ) * Complex.I) := by
      simp [complexMGF, mul_neg, neg_mul]
    rw [heq_neg, ProbabilityTheory.complexMGF_id_mul_I]
  rwa [← hchar]

private lemma norm_explosiveCharExt_neg_mul_I_le {ν t : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1)
    (ht : t ≠ 0) :
    ‖explosiveCharExt ν (-(t : ℂ) * Complex.I)‖ ≤
      (1 + Real.cos (ν * (Real.pi / 2)) * |t| ^ ν) ^ (-(1 + 1 / ν)) := by
  have ht_pos : 0 < |t| := abs_pos.mpr ht
  have hnorm_z : ‖-(t : ℂ) * Complex.I‖ = |t| := by simp
  have harg_abs : |(-(t : ℂ) * Complex.I).arg| = Real.pi / 2 := by
    have hre0 : (-(t : ℂ) * Complex.I).re = 0 := by simp
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · have him_pos : 0 < (-(t : ℂ) * Complex.I).im := by simp; linarith
      rw [Complex.arg_eq_pi_div_two_iff.mpr ⟨hre0, him_pos⟩, abs_of_pos (by positivity)]
    · have him_neg : (-(t : ℂ) * Complex.I).im < 0 := by simp; linarith
      rw [Complex.arg_eq_neg_pi_div_two_iff.mpr ⟨hre0, him_neg⟩, abs_neg,
        abs_of_pos (by positivity)]
  have hcos_eq : Real.cos (ν * (-(t : ℂ) * Complex.I).arg) = Real.cos (ν * (Real.pi / 2)) := by
    rcases abs_cases (-(t : ℂ) * Complex.I).arg with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [← h1, harg_abs]
    · rw [show (-(t : ℂ) * Complex.I).arg = -|(-(t : ℂ) * Complex.I).arg| by linarith,
        harg_abs, mul_neg, Real.cos_neg]
  have hcos_nn : 0 ≤ Real.cos (ν * (Real.pi / 2)) := by
    refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩ <;> nlinarith [Real.pi_pos]
  let w : ℂ := 1 + Complex.exp ((ν : ℂ) * Complex.log (-(t : ℂ) * Complex.I))
  have hw_re : w.re = 1 + Real.cos (ν * (Real.pi / 2)) * |t| ^ ν := by
    have h1 : ((ν : ℂ) * Complex.log (-(t : ℂ) * Complex.I)).re = ν * Real.log |t| := by
      simp [Complex.log_re]
    have h2 : ((ν : ℂ) * Complex.log (-(t : ℂ) * Complex.I)).im =
        ν * (-(t : ℂ) * Complex.I).arg := by
      simp [Complex.log_im]
    dsimp [w]
    change (1 : ℂ).re + (Complex.exp ((ν : ℂ) * Complex.log (-(t : ℂ) * Complex.I))).re = _
    rw [Complex.one_re, Complex.exp_re, h1, h2, hcos_eq,
      Real.rpow_def_of_pos ht_pos, mul_comm (Real.log |t|) ν]; ring
  have hw_pos : 1 ≤ w.re := by
    rw [hw_re]; linarith [mul_nonneg hcos_nn (Real.rpow_nonneg ht_pos.le ν)]
  have hw_base_pos : 0 < 1 + Real.cos (ν * (Real.pi / 2)) * |t| ^ ν := by linarith [hw_re]
  have hw_log_re :
      Real.log (1 + Real.cos (ν * (Real.pi / 2)) * |t| ^ ν) ≤ (Complex.log w).re := by
    rw [Complex.log_re]
    exact Real.log_le_log hw_base_pos (by rw [← hw_re]; exact Complex.re_le_norm w)
  have hmul_re : (-(1 + 1 / ν : ℂ) * Complex.log w).re = -(1 + 1 / ν) * (Complex.log w).re := by
    simp
  rw [explosiveCharExt]
  change ‖Complex.exp (-(1 + 1 / ν : ℂ) * Complex.log w)‖ ≤ _
  rw [Complex.norm_exp, hmul_re, Real.rpow_def_of_pos hw_base_pos, mul_comm (Real.log _)]
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hw_log_re (by linarith [one_div_pos.mpr hν0]))

private lemma norm_explosiveCharExt_one_neg_mul_I {t : ℝ} (ht : t ≠ 0) :
    ‖explosiveCharExt 1 (-(t : ℂ) * Complex.I)‖ = (1 + t ^ 2)⁻¹ := by
  have hz_ne : -(t : ℂ) * Complex.I ≠ 0 := by simp [ht]
  have h1 :
      Complex.exp ((1 : ℂ) * Complex.log (-(t : ℂ) * Complex.I)) = -(t : ℂ) * Complex.I := by
    rw [one_mul, Complex.exp_log hz_ne]
  have hw_ne : (1 - (t : ℂ) * Complex.I) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
  have hlog_eq : (1 + Complex.exp (((1 : ℝ) : ℂ) * Complex.log (-(t : ℂ) * Complex.I))) =
      1 - (t : ℂ) * Complex.I := by
    simp only [Complex.ofReal_one] at *; rw [h1]; ring
  rw [explosiveCharExt, hlog_eq, show -(1 + 1 / (1 : ℝ) : ℂ) = (-2 : ℤ) by norm_num]
  have hexp_zpow : Complex.exp ((-2 : ℤ) * Complex.log (1 - (t : ℂ) * Complex.I)) =
      (1 - (t : ℂ) * Complex.I) ^ (-2 : ℤ) := by
    rw [← Complex.cpow_intCast, Complex.cpow_def_of_ne_zero hw_ne]; ring_nf
  rw [show ((-2 : ℤ) : ℂ) * Complex.log (1 - (t : ℂ) * Complex.I) =
      (-2 : ℤ) * Complex.log (1 - (t : ℂ) * Complex.I) from rfl,
    hexp_zpow, norm_zpow, zpow_neg, zpow_two, Complex.norm_eq_sqrt_sq_add_sq]
  have hre : (1 - (t : ℂ) * Complex.I).re = 1 := by simp
  have him : (1 - (t : ℂ) * Complex.I).im = -t := by simp
  rw [hre, him, one_pow, neg_sq, Real.mul_self_sqrt (by positivity)]

private lemma tendsto_norm_charFun_map_mqpExplosiveLimitMeasure {ν : ℝ} (hν0 : 0 < ν)
    (hν1 : ν ≤ 1) :
    Tendsto (fun t : ℝ ↦
      ‖charFun ((mqpExplosiveLimitMeasure ν).map (Subtype.val : ℝ≥0 → ℝ)) t‖) atTop (𝓝 0) := by
  let μR := (mqpExplosiveLimitMeasure ν).map (Subtype.val : ℝ≥0 → ℝ)
  rcases eq_or_lt_of_le hν1 with rfl | hν_lt
  · have hbound : Tendsto (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) atTop (𝓝 0) := by
      refine tendsto_inv_atTop_zero.comp ?_
      have hsq : Tendsto (fun t : ℝ ↦ t ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
      exact tendsto_const_nhds.add_atTop hsq
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [charFun_map_mqpExplosiveLimitMeasure_ne_zero zero_lt_one le_rfl ht.ne',
      norm_explosiveCharExt_one_neg_mul_I ht.ne']
  · have hcos_pos : 0 < Real.cos (ν * (Real.pi / 2)) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    have hbase_top : Tendsto (fun t : ℝ ↦ 1 + Real.cos (ν * (Real.pi / 2)) * |t| ^ ν)
        atTop atTop := by
      have hrpow : Tendsto (fun t : ℝ ↦ |t| ^ ν) atTop atTop :=
        (tendsto_rpow_atTop hν0).comp (tendsto_abs_atTop_atTop.comp tendsto_id)
      exact tendsto_const_nhds.add_atTop (hrpow.const_mul_atTop hcos_pos)
    have hlog_top : Tendsto (fun t : ℝ ↦ Real.log (1 + Real.cos (ν * (Real.pi / 2)) * |t| ^ ν))
        atTop atTop := Real.tendsto_log_atTop.comp hbase_top
    have hexp_bot : Tendsto (fun t : ℝ ↦
        (1 + Real.cos (ν * (Real.pi / 2)) * |t| ^ ν) ^ (-(1 + 1 / ν))) atTop (𝓝 0) := by
      have hneg : Tendsto (fun t : ℝ ↦
          Real.log (1 + Real.cos (ν * (Real.pi / 2)) * |t| ^ ν) * -(1 + 1 / ν)) atTop atBot :=
        hlog_top.atTop_mul_neg (by linarith [one_div_pos.mpr hν0]) tendsto_const_nhds
      refine (Real.tendsto_exp_atBot.comp hneg).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hbase : 0 < 1 + Real.cos (ν * (Real.pi / 2)) * |t| ^ ν := by positivity
      dsimp only [Function.comp_apply]
      rw [Real.rpow_def_of_pos hbase]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_bot
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [charFun_map_mqpExplosiveLimitMeasure_ne_zero hν0 hν1 ht.ne']
    exact norm_explosiveCharExt_neg_mul_I_le hν0 hν1 ht.ne'

/-- For $0 < \nu \le 1$, `(mqpExplosiveLimitMeasure ν).map Subtype.val` is atomless
(`NullSingletonClass`). -/
theorem nullSingletonClass_map_mqpExplosiveLimitMeasure {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) :
    NullSingletonClass ((mqpExplosiveLimitMeasure ν).map (Subtype.val : ℝ≥0 → ℝ)) := by
  let μR := (mqpExplosiveLimitMeasure ν).map (Subtype.val : ℝ≥0 → ℝ)
  have hprob : IsProbabilityMeasure μR :=
    isProbabilityMeasure_map_mqpExplosiveLimitMeasure hν0 hν1
  have hlim0 := tendsto_norm_charFun_map_mqpExplosiveLimitMeasure hν0 hν1
  refine ⟨fun x₀ ↦ ?_⟩
  let ν₀ : Measure ℝ := μR.map (· - x₀)
  have hν₀_prob : IsProbabilityMeasure ν₀ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_id.sub_const x₀).aemeasurable).mpr hprob
  have hsinc : Tendsto (fun T : ℝ ↦ ∫ x, Real.sinc (T * x) ∂ν₀)
      atTop (𝓝 (∫ x, ({0} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) x ∂ν₀)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ (1 : ℝ))
      (Eventually.of_forall fun T ↦
        (Real.continuous_sinc.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun T ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]; exact Real.abs_sinc_le_one (T * x))
      (integrable_const (1 : ℝ)) (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x = 0
    · subst hx; simp
    · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hx)]
      have hx_pos : 0 < |x| := abs_pos.mpr hx
      refine Metric.tendsto_atTop.mpr fun ε hε ↦ ⟨max 1 ((|x| * ε)⁻¹ + 1), fun r hr ↦ ?_⟩
      have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hr)
      have hr_gt : (|x| * ε)⁻¹ < r := lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans hr)
      rw [Real.dist_eq, sub_zero, Real.sinc_of_ne_zero (mul_ne_zero hr_pos.ne' hx), abs_div,
        abs_mul, abs_of_pos hr_pos]
      exact (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)).trans_lt
        ((div_lt_iff₀ (mul_pos hr_pos hx_pos)).mpr
          (by linarith [(inv_lt_iff_one_lt_mul₀ (mul_pos hx_pos hε)).mp hr_gt]))
  have hind : ∫ x, ({0} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) x ∂ν₀ = μR.real {x₀} := by
    rw [integral_indicator_const (1 : ℝ) (measurableSet_singleton 0), smul_eq_mul, mul_one]
    have hmap : ν₀.real {0} = μR.real ((fun x : ℝ ↦ x - x₀) ⁻¹' {0}) :=
      map_measureReal_apply (measurable_id.sub_const x₀) (measurableSet_singleton 0)
    rw [hmap]
    congr 1; ext x; simp [sub_eq_zero]
  rw [hind] at hsinc
  have hnorm_char : Tendsto (fun T : ℝ ↦ ‖((2 * T : ℝ)⁻¹ : ℂ) * ∫ t in -T..T, charFun ν₀ t‖)
      atTop (𝓝 (μR.real {x₀})) := by
    have h1 : Tendsto (fun T : ℝ ↦ ((2 * T : ℝ)⁻¹ : ℂ) * ∫ t in -T..T, charFun ν₀ t)
        atTop (𝓝 (μR.real {x₀} : ℂ)) := by
      refine (Complex.continuous_ofReal.continuousAt.tendsto.comp hsinc).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      dsimp only [Function.comp_apply]
      rw [integral_charFun_Icc (μ := ν₀) hT]
      have h2T : (2 * (T : ℂ)) ≠ 0 := by norm_cast; positivity
      push_cast; rw [← mul_assoc, inv_mul_cancel₀ h2T, one_mul]
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg] using h1.norm
  have hces0 : Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ t in -T..T, ‖charFun μR t‖) atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hlim0 (ε / 2) (half_pos hε)
    let M : ℝ := max 1 M₀
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨max M (2 * M / ε + 1) + 1, fun T hT ↦ ?_⟩
    have hM_lt_T : M < T := by
      linarith [le_max_left M (2 * M / ε + 1)]
    have hT_pos : 0 < T := hM_pos.trans hM_lt_T
    have hInt : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ ↦ ‖charFun μR t‖) volume a b :=
      fun a b ↦ (intervalIntegrable_charFun (μ := μR)).norm
    have hsymm : (2 * T)⁻¹ * ∫ t in -T..T, ‖charFun μR t‖ =
        T⁻¹ * ∫ t in (0 : ℝ)..T, ‖charFun μR t‖ := by
      have heven : ∀ t : ℝ, ‖charFun μR (-t)‖ = ‖charFun μR t‖ := fun t ↦ by
        rw [charFun_neg, Complex.norm_conj]
      have hc := (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := T)
        (fun t ↦ ‖charFun μR t‖)).symm
      rw [neg_zero] at hc
      rw [← intervalIntegral.integral_add_adjacent_intervals (hInt (-T) 0) (hInt 0 T),
        hc.trans (intervalIntegral.integral_congr fun t _ ↦ heven t), ← two_mul]
      field_simp [hT_pos.ne']
    have h1 : ∫ t in (0 : ℝ)..M, ‖charFun μR t‖ ≤ M * 1 := by
      have hm := intervalIntegral.integral_mono_on hM_pos.le (hInt 0 M)
        (intervalIntegrable_const (c := (1 : ℝ))) fun t _ ↦ norm_charFun_le_one t
      rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
    have h2 : ∫ t in M..T, ‖charFun μR t‖ ≤ (T - M) * (ε / 2) := by
      have hm := intervalIntegral.integral_mono_on hM_lt_T.le (hInt M T)
        (intervalIntegrable_const (c := ε / 2)) fun t ht ↦ by
          have hd := hM₀ t ((le_max_right _ _).trans ht.1)
          rw [Real.dist_eq, sub_zero] at hd
          exact (abs_lt.mp hd).2.le
      rwa [intervalIntegral.integral_const, smul_eq_mul] at hm
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hInt 0 M) (hInt M T)
    have hdiv_le : T⁻¹ * ∫ t in (0 : ℝ)..T, ‖charFun μR t‖ ≤ ε / 2 + M / T := by
      rw [inv_mul_le_iff₀ hT_pos, show T * (ε / 2 + M / T) = T * (ε / 2) + M by
        field_simp [hT_pos.ne'], ← hsplit]
      nlinarith [hM_pos]
    have htail_lt : M / T < ε / 2 := by
      rw [div_lt_iff₀ hT_pos]
      have hT_gt : 2 * M / ε + 1 ≤ T := by linarith [le_max_right M (2 * M / ε + 1)]
      have h := mul_lt_mul_of_pos_left (by linarith : 2 * M / ε < T) hε
      have heq : ε * (2 * M / ε) = 2 * M := by field_simp [hε.ne']
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (by positivity))
      (intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ norm_nonneg _)), hsymm]
    linarith
  have hle : μR.real {x₀} ≤ 0 := by
    refine le_of_tendsto_of_tendsto hnorm_char hces0 ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    gcongr
    refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans_eq
      (intervalIntegral.integral_congr fun t _ ↦ ?_)
    rw [charFun_apply_real, charFun_apply_real]
    have hint_map : ∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂ν₀ =
        ∫ x : ℝ, Complex.exp ((t : ℂ) * ((x - x₀ : ℝ) : ℂ) * Complex.I) ∂μR :=
      integral_map (μ := μR) (φ := fun x : ℝ ↦ x - x₀)
        (measurable_id.sub_const x₀).aemeasurable
        ((Complex.continuous_exp.comp
          ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_id)).mul
            continuous_const)).aestronglyMeasurable)
    rw [hint_map]
    have heq : (fun x : ℝ ↦ Complex.exp ((t : ℂ) * ((x - x₀ : ℝ) : ℂ) * Complex.I)) =
        fun x : ℝ ↦ Complex.exp (-(t * x₀ * Complex.I)) * Complex.exp (t * x * Complex.I) := by
      ext x; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [heq, integral_const_mul, norm_mul,
      show -((t : ℂ) * x₀ * Complex.I) = ((-t * x₀ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  exact (measureReal_eq_zero_iff (μ := μR) (s := {x₀})).mp (le_antisymm hle measureReal_nonneg)

/-- For $0 < \nu \le 1$, `mqpExplosiveLimitMeasure ν` is atomless (`NullSingletonClass`). -/
theorem nullSingletonClass_mqpExplosiveLimitMeasure {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) :
    NullSingletonClass (mqpExplosiveLimitMeasure ν) := by
  have hnoatom := nullSingletonClass_map_mqpExplosiveLimitMeasure hν0 hν1
  refine ⟨fun x ↦ ?_⟩
  have hmap : ((mqpExplosiveLimitMeasure ν).map (Subtype.val : ℝ≥0 → ℝ)) {(x : ℝ)} =
      (mqpExplosiveLimitMeasure ν) ((fun y : ℝ≥0 ↦ (y : ℝ)) ⁻¹' {(x : ℝ)}) :=
    Measure.map_apply measurable_coe_nnreal (measurableSet_singleton (x : ℝ))
  have hpre : (fun y : ℝ≥0 ↦ (y : ℝ)) ⁻¹' {(x : ℝ)} = {x} := by
    ext y; simp
  have hs : ((mqpExplosiveLimitMeasure ν).map (Subtype.val : ℝ≥0 → ℝ)) {(x : ℝ)} = 0 :=
    hnoatom.measure_singleton (x : ℝ)
  rwa [hmap, hpre] at hs

/-- Alias for `nullSingletonClass_map_mqpExplosiveLimitMeasure`. -/
theorem noAtoms_map_mqpExplosiveLimitMeasure {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) :
    NullSingletonClass ((mqpExplosiveLimitMeasure ν).map (Subtype.val : ℝ≥0 → ℝ)) :=
  nullSingletonClass_map_mqpExplosiveLimitMeasure hν0 hν1

/-- Alias for `nullSingletonClass_mqpExplosiveLimitMeasure`. -/
theorem noAtoms_mqpExplosiveLimitMeasure {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) :
    NullSingletonClass (mqpExplosiveLimitMeasure ν) :=
  nullSingletonClass_mqpExplosiveLimitMeasure hν0 hν1

/-- Continuity of the explosive limit CDF $G(x)$ (`mqpExplosiveLimitCDF ν`) for $0 < \nu \le 1$,
together with the strict-inequality identity
$\mathbb{P}_{\nu}\{Y < x\} = G(x)$ on $\mathbb{R}_{\ge 0}$ and $\mathbb{R}$. -/
theorem continuous_mqpExplosiveLimitCDF {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) :
    Continuous (mqpExplosiveLimitCDF ν) ∧
    (∀ x : ℝ, ((mqpExplosiveLimitMeasure ν).map (Subtype.val : ℝ≥0 → ℝ)).real (Iio x) =
      mqpExplosiveLimitCDF ν x) ∧
    (∀ x : ℝ, (mqpExplosiveLimitMeasure ν).real {y : ℝ≥0 | (y : ℝ) < x} =
      mqpExplosiveLimitCDF ν x) := by
  have hprob := isProbabilityMeasure_map_mqpExplosiveLimitMeasure hν0 hν1
  have hnoatom := nullSingletonClass_map_mqpExplosiveLimitMeasure hν0 hν1
  have hcont : Continuous (mqpExplosiveLimitCDF ν) := by
    rw [mqpExplosiveLimitCDF_def]
    exact MeasureTheory.Measure.continuous_cdf_of_noAtoms
      ((mqpExplosiveLimitMeasure ν).map (Subtype.val : ℝ≥0 → ℝ))
  have hIio : ∀ x : ℝ, ((mqpExplosiveLimitMeasure ν).map (Subtype.val : ℝ≥0 → ℝ)).real (Iio x) =
      mqpExplosiveLimitCDF ν x := fun x ↦ by
    have hsplit : Iic x = Iio x ∪ {x} := (Iio_union_right (a := x)).symm
    have hdisj : Disjoint (Iio x) {x} := Set.disjoint_singleton_right.mpr (lt_irrefl x)
    have hzero_s : ((mqpExplosiveLimitMeasure ν).map (Subtype.val : ℝ≥0 → ℝ)).real {x} = 0 :=
      (measureReal_eq_zero_iff (μ := (mqpExplosiveLimitMeasure ν).map (Subtype.val : ℝ≥0 → ℝ))
        (s := {x})).mpr (hnoatom.measure_singleton x)
    rw [mqpExplosiveLimitCDF_def, cdf_eq_real, hsplit,
      measureReal_union hdisj (measurableSet_singleton x), hzero_s, add_zero]
  refine ⟨hcont, hIio, fun x ↦ ?_⟩
  have hmap : ((mqpExplosiveLimitMeasure ν).map (Subtype.val : ℝ≥0 → ℝ)).real (Iio x) =
      (mqpExplosiveLimitMeasure ν).real ((fun y : ℝ≥0 ↦ (y : ℝ)) ⁻¹' Iio x) :=
    map_measureReal_apply measurable_coe_nnreal measurableSet_Iio
  rw [← hIio x, hmap]
  rfl

/-! ### 3. Laplace continuity theorem on $\mathbb{R}_{\ge 0}$ -/

private lemma isCompact_closedBall_zero_nnreal (R : ℝ) :
    IsCompact (Metric.closedBall (0 : ℝ≥0) R) := by
  by_cases hR : 0 ≤ R
  · have heq : Metric.closedBall (0 : ℝ≥0) R = Icc (0 : ℝ≥0) (NNReal.mk R hR) := by
      ext y
      rw [Metric.mem_closedBall, NNReal.dist_eq, NNReal.coe_zero, sub_zero,
        abs_of_nonneg (NNReal.coe_nonneg y), mem_Icc]
      exact ⟨fun hy ↦ ⟨zero_le, NNReal.coe_le_coe.mp hy⟩, fun hy ↦ NNReal.coe_le_coe.mpr hy.2⟩
    rw [heq]
    exact isCompact_Icc
  · have heq : Metric.closedBall (0 : ℝ≥0) R = ∅ := by
      ext y
      simp only [Metric.mem_closedBall, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (not_le.mp hR) dist_nonneg
    rw [heq]
    exact isCompact_empty

private lemma tendsto_probabilityMeasure_of_tendsto_laplaceTransform {μ : ℝ → Measure ℝ≥0}
    (ν₀ : Measure ℝ≥0) [IsProbabilityMeasure ν₀]
    (hlap : ∀ θ > 0, Tendsto (fun t ↦ TauCeti.laplaceTransform (μ t) θ)
      atTop (𝓝 (TauCeti.laplaceTransform ν₀ θ))) :
    ∀ ns : ℕ → ℝ, Tendsto ns atTop atTop →
      ∀ hns : ∀ k, IsProbabilityMeasure (μ (ns k)),
      Tendsto (fun k ↦ @Measure.toProbabilityMeasure _ _ (μ (ns k)) (hns k))
        atTop (𝓝 ν₀.toProbabilityMeasure) := by
  intro ns hns hns_prob
  let Pseq : ℕ → ProbabilityMeasure ℝ≥0 :=
    fun k ↦ @Measure.toProbabilityMeasure _ _ (μ (ns k)) (hns_prob k)
  have htight : IsTightMeasureSet {((η : ProbabilityMeasure ℝ≥0) : Measure ℝ≥0) |
      η ∈ Set.range Pseq} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    by_cases hε_top : ε = ⊤
    · subst hε_top; exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
    let δ : ℝ := min 1 (ε.toReal)
    have hδ_pos : 0 < δ := lt_min zero_lt_one (ENNReal.toReal_pos hε.ne' hε_top)
    have hν_cont : ContinuousWithinAt (TauCeti.laplaceTransform ν₀) (Ici 0) 0 :=
      TauCeti.continuousOn_Ici_laplaceTransform ν₀ 0 (mem_Ici.mpr le_rfl)
    have hν0 : TauCeti.laplaceTransform ν₀ 0 = 1 := by
      rw [TauCeti.laplaceTransform_zero, probReal_univ]
    rw [ContinuousWithinAt, hν0, Metric.tendsto_nhdsWithin_nhds] at hν_cont
    obtain ⟨η, hη_pos, hη_close⟩ := hν_cont (δ / 8) (by positivity)
    set θ : ℝ := η / 2
    have hθ_pos : 0 < θ := half_pos hη_pos
    have hθ_gap : 1 - TauCeti.laplaceTransform ν₀ θ < δ / 8 := by
      have hd := hη_close (mem_Ici.mpr hθ_pos.le) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hθ_pos]; exact half_lt_self hη_pos)
      rw [Real.dist_eq, abs_sub_comm] at hd
      exact (abs_lt.mp hd).2
    have hlap_ns := (hlap θ hθ_pos).comp hns
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hlap_ns (δ / 8) (by positivity)
    let Sfin : Finset ℕ := Finset.range K
    have htail_k : ∀ k : ℕ, ∃ R_k : ℝ, 0 < R_k ∧
        (μ (ns k)) (Metric.closedBall (0 : ℝ≥0) R_k)ᶜ ≤ ENNReal.ofReal δ := by
      intro k
      have hcont_k := TauCeti.continuousOn_Ici_laplaceTransform (μ (ns k)) 0 (mem_Ici.mpr le_rfl)
      have h0_k : TauCeti.laplaceTransform (μ (ns k)) 0 = 1 := by
        rw [TauCeti.laplaceTransform_zero, probReal_univ]
      rw [ContinuousWithinAt, h0_k, Metric.tendsto_nhdsWithin_nhds] at hcont_k
      obtain ⟨r, hr_pos, hr_close⟩ := hcont_k (δ / 4) (by positivity)
      set xk : ℝ := r / 2
      have hxk_pos : 0 < xk := half_pos hr_pos
      have hgap_k : 1 - TauCeti.laplaceTransform (μ (ns k)) xk < δ / 4 := by
        have hd := hr_close (mem_Ici.mpr hxk_pos.le) (by
          rw [Real.dist_eq, sub_zero, abs_of_pos hxk_pos]; exact half_lt_self hr_pos)
        rw [Real.dist_eq, abs_sub_comm] at hd
        exact (abs_lt.mp hd).2
      let Rk : ℝ := Real.log 2 / xk
      have hRk_pos : 0 < Rk := div_pos (Real.log_pos one_lt_two) hxk_pos
      refine ⟨Rk, hRk_pos, (TauCeti.measure_compl_closedBall_le_sub_laplaceTransform_div
        (μ (ns k)) hxk_pos hRk_pos).trans (ENNReal.ofReal_le_ofReal ?_)⟩
      have hexp_eq : 1 - Real.exp (-(xk * Rk)) = 1 / 2 := by
        dsimp [Rk]
        rw [mul_div_cancel₀ _ hxk_pos.ne', Real.exp_neg, Real.exp_log two_pos]
        norm_num
      have hreal1 : (μ (ns k)).real univ = 1 := probReal_univ
      rw [hreal1, hexp_eq]
      linarith
    choose R_k hRk_pos hRk_le using htail_k
    let R_fin : ℝ := if hK0 : K = 0 then 1 else
      Sfin.sup' ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hK0)⟩ R_k
    let R : ℝ := max (Real.log 2 / θ) R_fin
    have hR_pos : 0 < R := lt_of_lt_of_le (div_pos (Real.log_pos one_lt_two) hθ_pos)
      (le_max_left _ _)
    refine ⟨Metric.closedBall (0 : ℝ≥0) R, isCompact_closedBall_zero_nnreal R, ?_⟩
    rintro _ ⟨η, ⟨k, rfl⟩, rfl⟩
    change (μ (ns k)) (Metric.closedBall (0 : ℝ≥0) R)ᶜ ≤ ε
    have hδ_le_ε : ENNReal.ofReal δ ≤ ε := ENNReal.ofReal_le_of_le_toReal (min_le_right _ _)
    by_cases hk : k < K
    · have hKpos : K ≠ 0 := by omega
      have hk_mem : k ∈ Sfin := Finset.mem_range.mpr hk
      have hRk_le_R : R_k k ≤ R := by
        have h1 : R_k k ≤ Sfin.sup' ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hKpos)⟩ R_k :=
          Finset.le_sup' R_k hk_mem
        exact le_trans (by simpa [R_fin, hKpos] using h1) (le_max_right _ _)
      have hcompl_sub : (Metric.closedBall (0 : ℝ≥0) R)ᶜ ⊆
          (Metric.closedBall (0 : ℝ≥0) (R_k k))ᶜ :=
        compl_subset_compl.mpr (Metric.closedBall_subset_closedBall hRk_le_R)
      exact ((measure_mono hcompl_sub).trans (hRk_le k)).trans hδ_le_ε
    · have hk_ge : K ≤ k := not_lt.mp hk
      have hd_k := hK k hk_ge
      rw [Function.comp_apply, Real.dist_eq] at hd_k
      have hgap_k : 1 - TauCeti.laplaceTransform (μ (ns k)) θ < δ / 4 := by
        have := (abs_lt.mp hd_k).1
        linarith
      have hexp_le : Real.exp (-(θ * R)) ≤ 1 / 2 := by
        have hmul : Real.log 2 ≤ θ * R := by
          have := le_max_left (Real.log 2 / θ) R_fin
          exact (div_le_iff₀' hθ_pos).mp this
        calc Real.exp (-(θ * R))
            ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (neg_le_neg hmul)
          _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log two_pos, one_div]
      have hdenom : 1 / 2 ≤ 1 - Real.exp (-(θ * R)) := by linarith
      have hbound := TauCeti.measure_compl_closedBall_le_sub_laplaceTransform_div
        (μ (ns k)) hθ_pos hR_pos
      have hreal1 : (μ (ns k)).real univ = 1 := probReal_univ
      rw [hreal1] at hbound
      refine (hbound.trans (ENNReal.ofReal_le_ofReal ?_)).trans hδ_le_ε
      have hnonneg : 0 ≤ 1 - TauCeti.laplaceTransform (μ (ns k)) θ := by
        have := TauCeti.laplaceTransform_apply (μ (ns k)) θ
        have hle1 : TauCeti.laplaceTransform (μ (ns k)) θ ≤ 1 := by
          rw [this]
          calc ∫ x : ℝ≥0, Real.exp (-(θ * (x : ℝ))) ∂μ (ns k)
              ≤ ∫ _ : ℝ≥0, (1 : ℝ) ∂μ (ns k) :=
                integral_mono (TauCeti.integrable_exp_neg_mul _ hθ_pos.le)
                  (integrable_const 1) fun x ↦ TauCeti.exp_neg_mul_le_one hθ_pos.le x
            _ = 1 := by simp
        linarith
      exact (div_le_div_of_nonneg_left hnonneg (by positivity) hdenom).trans (by linarith)
  have hcomp : IsCompact (closure (Set.range Pseq)) :=
    isCompact_closure_of_isTightMeasureSet htight
  refine hcomp.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun k ↦ subset_closure (Set.mem_range_self k)) fun η hη hclust ↦ ?_
  have hl_eq : ∀ n : ℕ, TauCeti.laplaceTransform (η : Measure ℝ≥0) n =
      TauCeti.laplaceTransform ν₀ n := fun n ↦ by
    rcases n.eq_zero_or_pos with rfl | hn_pos
    · simp only [Nat.cast_zero, TauCeti.laplaceTransform_zero, probReal_univ]
    · have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      let f : ℝ≥0 →ᵇ ℝ := TauCeti.laplaceKernelBoundedContinuous hn_real.le
      have hcont_f : Continuous (fun ρ : ProbabilityMeasure ℝ≥0 ↦ ∫ x, f x ∂(ρ : Measure ℝ≥0)) :=
        ProbabilityMeasure.continuous_integral_boundedContinuousFunction f
      have hclust_f : MapClusterPt (∫ x, f x ∂(η : Measure ℝ≥0)) atTop
          (fun k ↦ ∫ x, f x ∂(Pseq k : Measure ℝ≥0)) :=
        hclust.continuousAt_comp hcont_f.continuousAt
      have htend_f : Tendsto (fun k ↦ ∫ x, f x ∂(Pseq k : Measure ℝ≥0))
          atTop (𝓝 (TauCeti.laplaceTransform ν₀ n)) := by
        refine ((hlap n hn_real).comp hns).congr fun k ↦ ?_
        dsimp only [Function.comp_apply, Pseq]
        rw [Measure.coe_toProbabilityMeasure, TauCeti.laplaceTransform_apply]
        exact integral_congr_ae (ae_of_all _ fun x ↦
          (TauCeti.laplaceKernelBoundedContinuous_apply hn_real.le x).symm)
      have hη_eq : ∫ x, f x ∂(η : Measure ℝ≥0) = TauCeti.laplaceTransform ν₀ n := by
        obtain ⟨ψ, hψ_mono, hψ_lim⟩ := hclust_f.tendsto_subseq
        exact tendsto_nhds_unique hψ_lim (htend_f.comp hψ_mono.tendsto_atTop)
      rw [TauCeti.laplaceTransform_apply]
      have hcongr_η : ∫ x : ℝ≥0, Real.exp (-((n : ℝ) * (x : ℝ))) ∂(η : Measure ℝ≥0) =
          ∫ x, f x ∂(η : Measure ℝ≥0) :=
        integral_congr_ae (ae_of_all _ fun x ↦
          (TauCeti.laplaceKernelBoundedContinuous_apply hn_real.le x).symm)
      rwa [hcongr_η]
  exact ProbabilityMeasure.toMeasure_injective
    (TauCeti.Measure.ext_of_forall_laplaceTransform_natCast_eq hl_eq)

/-- Laplace continuity theorem on $\mathbb{R}_{\ge 0}$ along `atTop`: if probability measures
`μ t` on $\mathbb{R}_{\ge 0}$ satisfy $\int_{[0, \infty)} e^{-\theta x}\,\mu_t(dx) \to
\int_{[0, \infty)} e^{-\theta x}\,\nu_0(dx)$ for every $\theta > 0$, then their pushforward CDFs
converge at every continuity point of the limiting CDF. -/
theorem tendsto_cdf_of_tendsto_laplaceTransform {μ : ℝ → Measure ℝ≥0}
    (hprob : ∀ᶠ t in atTop, IsProbabilityMeasure (μ t)) (ν₀ : Measure ℝ≥0)
    [IsProbabilityMeasure ν₀]
    (hlap : ∀ θ > 0, Tendsto (fun t ↦ TauCeti.laplaceTransform (μ t) θ)
      atTop (𝓝 (TauCeti.laplaceTransform ν₀ θ))) :
    ∀ x : ℝ, ContinuousAt (cdf (ν₀.map (Subtype.val : ℝ≥0 → ℝ))) x →
      Tendsto (fun t ↦ cdf ((μ t).map (Subtype.val : ℝ≥0 → ℝ)) x) atTop
        (𝓝 (cdf (ν₀.map (Subtype.val : ℝ≥0 → ℝ)) x)) := by
  intro x hx
  refine Filter.tendsto_of_seq_tendsto fun ns hns ↦ ?_
  have hns_prob_ev : ∀ᶠ k in atTop, IsProbabilityMeasure (μ (ns k)) := hns.eventually hprob
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hns_prob_ev
  let ns' : ℕ → ℝ := fun k ↦ ns (k + K₀)
  have hns' : Tendsto ns' atTop atTop := hns.comp (tendsto_add_atTop_nat K₀)
  have hns'_prob : ∀ k, IsProbabilityMeasure (μ (ns' k)) := fun k ↦ hK₀ (k + K₀) (by omega)
  have hweak' := tendsto_probabilityMeasure_of_tendsto_laplaceTransform
    ν₀ hlap ns' hns' hns'_prob
  let Pseq' : ℕ → ProbabilityMeasure ℝ≥0 :=
    fun k ↦ @Measure.toProbabilityMeasure _ _ (μ (ns' k)) (hns'_prob k)
  have hmap_cont : Continuous (fun ρ : ProbabilityMeasure ℝ≥0 ↦
      ρ.map (NNReal.toReal : ℝ≥0 → ℝ)) :=
    ProbabilityMeasure.continuous_map_of_measurable NNReal.continuous_coe
      measurable_coe_nnreal_real
  have hweakR' : Tendsto (fun k ↦ (Pseq' k).map (NNReal.toReal : ℝ≥0 → ℝ))
      atTop (𝓝 (ν₀.toProbabilityMeasure.map (NNReal.toReal : ℝ≥0 → ℝ))) :=
    (hmap_cont.tendsto ν₀.toProbabilityMeasure).comp hweak'
  have hcoe_eq (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ] :
      ((ρ.toProbabilityMeasure.map (NNReal.toReal : ℝ≥0 → ℝ) : ProbabilityMeasure ℝ) :
        Measure ℝ) = ρ.map (Subtype.val : ℝ≥0 → ℝ) := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure]
    rfl
  have hx' : ContinuousAt (cdf ((ν₀.toProbabilityMeasure.map (NNReal.toReal : ℝ≥0 → ℝ) :
      ProbabilityMeasure ℝ) : Measure ℝ)) x := by
    simpa only [hcoe_eq ν₀] using hx
  have hcdf' := ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hweakR' hx'
  have hcdf_shift : Tendsto (fun k ↦ cdf ((μ (ns (k + K₀))).map (Subtype.val : ℝ≥0 → ℝ)) x)
      atTop (𝓝 (cdf (ν₀.map (Subtype.val : ℝ≥0 → ℝ)) x)) := by
    simpa only [Pseq', ns', hcoe_eq, hcoe_eq ν₀] using hcdf'
  exact (tendsto_add_atTop_iff_nat K₀).mp hcdf_shift

/-- For an atomless limiting law $\nu_0$ on $\mathbb{R}_{\ge 0}$, Laplace transform convergence
implies $\mu_t\{y \ge 0 : y < x\} \to \mathrm{cdf}(\nu_0.\mathrm{map\ val})(x)$ for all
$x \in \mathbb{R}$. -/
theorem tendsto_measureReal_Iio_of_tendsto_laplaceTransform {μ : ℝ → Measure ℝ≥0}
    (hprob : ∀ᶠ t in atTop, IsProbabilityMeasure (μ t)) (ν₀ : Measure ℝ≥0)
    [IsProbabilityMeasure ν₀]
    [hnoatom : NullSingletonClass (ν₀.map (Subtype.val : ℝ≥0 → ℝ))]
    (hlap : ∀ θ > 0, Tendsto (fun t ↦ TauCeti.laplaceTransform (μ t) θ)
      atTop (𝓝 (TauCeti.laplaceTransform ν₀ θ))) :
    ∀ x : ℝ, Tendsto (fun t ↦ (μ t).real {y : ℝ≥0 | (y : ℝ) < x}) atTop
      (𝓝 (cdf (ν₀.map (Subtype.val : ℝ≥0 → ℝ)) x)) := by
  intro x
  have hprobR : IsProbabilityMeasure (ν₀.map (Subtype.val : ℝ≥0 → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_coe_nnreal.aemeasurable).mpr ‹_›
  have hcont_ν₀ : Continuous (cdf (ν₀.map (Subtype.val : ℝ≥0 → ℝ))) :=
    MeasureTheory.Measure.continuous_cdf_of_noAtoms (ν₀.map (Subtype.val : ℝ≥0 → ℝ))
  have hle_tend : Tendsto (fun t ↦ cdf ((μ t).map (Subtype.val : ℝ≥0 → ℝ)) x) atTop
      (𝓝 (cdf (ν₀.map (Subtype.val : ℝ≥0 → ℝ)) x)) :=
    tendsto_cdf_of_tendsto_laplaceTransform hprob ν₀ hlap x hcont_ν₀.continuousAt
  have hcont_at : ContinuousAt (cdf (ν₀.map (Subtype.val : ℝ≥0 → ℝ))) x :=
    hcont_ν₀.continuousAt
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ_close⟩ := Metric.continuousAt_iff.mp hcont_at (ε / 2) (half_pos hε)
  set y : ℝ := x - δ / 2
  have hy_lt : y < x := sub_lt_self x (half_pos hδ)
  have hy_cdf_lim := tendsto_cdf_of_tendsto_laplaceTransform hprob ν₀ hlap y
    hcont_ν₀.continuousAt
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hy_cdf_lim (ε / 2) (half_pos hε)
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hle_tend ε hε
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp hprob
  refine ⟨max T₀ (max T₁ T₂), fun t ht ↦ ?_⟩
  have hprob_t : IsProbabilityMeasure (μ t) :=
    hT₂ t ((le_max_right _ _).trans ((le_max_right _ _).trans ht))
  have hdist_y : dist (cdf ((μ t).map (Subtype.val : ℝ≥0 → ℝ)) y)
      (cdf (ν₀.map (Subtype.val : ℝ≥0 → ℝ)) y) < ε / 2 :=
    hT₀ t ((le_max_left _ _).trans ht)
  have hdist_x : dist (cdf ((μ t).map (Subtype.val : ℝ≥0 → ℝ)) x)
      (cdf (ν₀.map (Subtype.val : ℝ≥0 → ℝ)) x) < ε :=
    hT₁ t ((le_max_left _ _).trans ((le_max_right _ _).trans ht))
  have hdist_xy : dist (cdf (ν₀.map (Subtype.val : ℝ≥0 → ℝ)) y)
      (cdf (ν₀.map (Subtype.val : ℝ≥0 → ℝ)) x) < ε / 2 := by
    refine hδ_close ?_
    rw [Real.dist_eq, show y - x = -(δ / 2) by dsimp [y]; ring, abs_neg,
      abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have hmap_val (z : ℝ) : (μ t).map (Subtype.val : ℝ≥0 → ℝ) =
      (μ t).map (NNReal.toReal : ℝ≥0 → ℝ) := rfl
  have hmap_nn (z : ℝ) : cdf ((μ t).map (Subtype.val : ℝ≥0 → ℝ)) z =
      (μ t).real {w : ℝ≥0 | (w : ℝ) ≤ z} := by
    rw [hmap_val z, MeasureTheory.Measure.cdf_map (μ t) (NNReal.toReal : ℝ≥0 → ℝ)
      measurable_coe_nnreal_real.aemeasurable z]
    rfl
  have hmono_le : cdf ((μ t).map (Subtype.val : ℝ≥0 → ℝ)) y ≤
      (μ t).real {w : ℝ≥0 | (w : ℝ) < x} := by
    rw [hmap_nn y]
    exact measureReal_mono fun w (hw : (w : ℝ) ≤ y) ↦ hw.trans_lt hy_lt
  have hle_up : (μ t).real {w : ℝ≥0 | (w : ℝ) < x} ≤
      cdf ((μ t).map (Subtype.val : ℝ≥0 → ℝ)) x := by
    rw [hmap_nn x]
    exact measureReal_mono fun w (hw : (w : ℝ) < x) ↦ hw.le
  rw [Real.dist_eq] at hdist_y hdist_x hdist_xy ⊢
  rw [abs_lt] at hdist_y hdist_x hdist_xy ⊢
  exact ⟨by linarith, by linarith⟩

/-! ### 4. First-order Erlang specialization ($\nu = 1$) and heavy-tailed benchmark -/

/-- At $\nu = 1$, the pushforward `(mqpExplosiveLimitMeasure 1).map Subtype.val` equals the
Erlang(2, 1) distribution `gammaMeasure 2 1`. -/
theorem map_mqpExplosiveLimitMeasure_one_eq_gammaMeasure :
    (mqpExplosiveLimitMeasure 1).map (Subtype.val : ℝ≥0 → ℝ) = gammaMeasure 2 1 := by
  have hprob1 : IsProbabilityMeasure (mqpExplosiveLimitMeasure 1) :=
    isProbabilityMeasure_mqpExplosiveLimitMeasure zero_lt_one le_rfl
  have hprobG : IsProbabilityMeasure (gammaMeasure 2 1) :=
    isProbabilityMeasure_gammaMeasure two_pos one_pos
  let γNN : Measure ℝ≥0 := (gammaMeasure 2 1).map Real.toNNReal
  have hγNN_prob : IsProbabilityMeasure γNN :=
    (Measure.isProbabilityMeasure_map_iff continuous_real_toNNReal.measurable.aemeasurable).mpr
      hprobG
  have hγ_map_back : γNN.map (Subtype.val : ℝ≥0 → ℝ) = gammaMeasure 2 1 := by
    have hmap_val : γNN.map (Subtype.val : ℝ≥0 → ℝ) = γNN.map (NNReal.toReal : ℝ≥0 → ℝ) := rfl
    rw [hmap_val]
    dsimp [γNN]
    rw [Measure.map_map measurable_coe_nnreal_real continuous_real_toNNReal.measurable]
    have hae : (NNReal.toReal ∘ Real.toNNReal) =ᵐ[gammaMeasure 2 1] id := by
      filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure 2 1] with x hx
      exact Real.coe_toNNReal x hx.le
    rw [Measure.map_congr hae, Measure.map_id]
  have hnn_eq : mqpExplosiveLimitMeasure 1 = γNN := by
    refine TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun θ hθ ↦ ?_
    have hlap1 :=
      (representsLaplace_mqpExplosiveLimitMeasure zero_lt_one le_rfl).eq_laplaceTransform hθ
    rw [TauCeti.laplaceTransform_apply] at hlap1
    have hcongr1 : ∫ x : ℝ≥0, Real.exp (-θ * (x : ℝ)) ∂mqpExplosiveLimitMeasure 1 =
        ∫ x : ℝ≥0, Real.exp (-(θ * (x : ℝ))) ∂mqpExplosiveLimitMeasure 1 :=
      integral_congr_ae (ae_of_all _ fun x ↦ by ring_nf)
    rw [hcongr1, ← hlap1, Real.rpow_one,
      show -(1 + 1 / (1 : ℝ)) = (-2 : ℝ) by norm_num]
    have hmgf := TauCeti.Probability.mgf_id_gammaMeasure (a := 2) (r := 1) two_pos one_pos
      (t := -θ) (by linarith)
    rw [mgf] at hmgf
    have hint_γNN : ∫ x : ℝ≥0, Real.exp (-θ * (x : ℝ)) ∂γNN =
        ∫ x : ℝ, Real.exp (-θ * x) ∂gammaMeasure 2 1 := by
      have hint_meas : AEStronglyMeasurable (fun x : ℝ≥0 ↦ Real.exp (-θ * (x : ℝ))) γNN :=
        (Real.continuous_exp.comp
          (continuous_const.mul NNReal.continuous_coe)).aestronglyMeasurable
      dsimp [γNN]
      rw [integral_map continuous_real_toNNReal.measurable.aemeasurable hint_meas]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure 2 1] with x hx
      exact congrArg Real.exp (congrArg (-θ * ·) (Real.coe_toNNReal x hx.le))
    rw [hint_γNN]
    have hint_id : (∫ x : ℝ, Real.exp (-θ * id x) ∂gammaMeasure 2 1) =
        (1 - (-θ) / 1) ^ (-(2 : ℝ)) := hmgf
    simpa [id_eq, sub_neg_eq_add, div_one, add_comm] using hint_id.symm
  rw [hnn_eq, hγ_map_back]

/-- First-order Erlang specialization (`main.tex` lines 1595–1600): at $\nu = 1$,
`mqpExplosiveLimitCDF 1` equals $1 - e^{-x} - x e^{-x}$ for $x \ge 0$ and $0$ for $x \le 0$. -/
theorem mqpExplosiveLimitCDF_one_eq_erlang :
    (mqpExplosiveLimitMeasure 1).map (Subtype.val : ℝ≥0 → ℝ) = gammaMeasure 2 1 ∧
    (∀ x : ℝ, x ≤ 0 → mqpExplosiveLimitCDF 1 x = 0) ∧
    (∀ x : ℝ, 0 ≤ x → mqpExplosiveLimitCDF 1 x = 1 - Real.exp (-x) - x * Real.exp (-x)) := by
  have hmeas := map_mqpExplosiveLimitMeasure_one_eq_gammaMeasure
  refine ⟨hmeas, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [mqpExplosiveLimitCDF_def, hmeas,
      TauCeti.Probability.cdf_gammaMeasure_eq two_pos one_pos x, one_mul,
      TauCeti.regularizedGamma_eq_zero_of_nonpos_right 2 hx]
  · rw [mqpExplosiveLimitCDF_def, hmeas,
      TauCeti.Probability.cdf_gammaMeasure_eq two_pos one_pos x, one_mul,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      TauCeti.regularizedGamma_natCast (by norm_num : (2 : ℕ) ≠ 0) hx,
      Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
    ring

/-- Heavy-tailed regular-variation benchmark: for every $\nu \in (0, 1]$,
`powerLawCriticalMBPRates ν` defines a critical, explosive Markov branching process with
regularly varying infinitesimal generator of index $1 + \nu$ and slowly varying factor
$L \equiv 1$; moreover for $\nu \in (0, 1)$, its factorial second moment diverges. -/
theorem hasCriticalRegularVariation_powerLawCriticalMBPRates {ν : ℝ} (hν : ν ∈ Ioc (0 : ℝ) 1) :
    HasFiniteBranchingMean (powerLawCriticalMBPRates ν) ∧
    IsCriticalMBP (powerLawCriticalMBPRates ν) ∧
    IsExplosiveMQP (powerLawCriticalMBPRates ν) ∧
    HasCriticalRegularVariation (powerLawCriticalMBPRates ν) ν (fun _ ↦ 1) ∧
    (ν < 1 →
      ¬ Summable (fun j : ℕ ↦ (j : ℝ) * ((j : ℝ) - 1) * powerLawCriticalMBPRates ν j)) := by
  have hcrit : IsCriticalMBP (powerLawCriticalMBPRates ν) :=
    isCriticalMBP_powerLawCriticalMBPRates hν
  have hfin : HasFiniteBranchingMean (powerLawCriticalMBPRates ν) :=
    hcrit.hasFiniteBranchingMean
  have hexp : IsExplosiveMQP (powerLawCriticalMBPRates ν) :=
    (isExplosiveMQP_iff_isCriticalMBP hfin).mpr hcrit
  have hrv : HasCriticalRegularVariation (powerLawCriticalMBPRates ν) ν (fun _ ↦ 1) := by
    rw [hasCriticalRegularVariation_iff]
    refine ⟨hν.1, hν.2, Asymptotics.isSlowlyVarying_const zero_lt_one, measurable_const,
      fun s hs ↦ ?_⟩
    rw [mbpInfinitesimalPGF_powerLawCriticalMBPRates hν ⟨hs.1, hs.2.le⟩, mul_one]
  refine ⟨hfin, hcrit, hexp, hrv, fun hν_lt ↦ ?_⟩
  exact not_summable_second_moment_powerLawCriticalMBPRates ⟨hν.1, hν_lt⟩

end Papers.arxiv_2201_01941

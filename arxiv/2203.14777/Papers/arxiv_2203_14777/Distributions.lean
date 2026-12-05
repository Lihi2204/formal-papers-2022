module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domenico Amato, Giosue' Lo Bosco, Raffaele
   Giancarlo, "On the Suitability of Neural Networks as Building Blocks for The Design of
   Efficient Learned Indexes", arXiv:2203.14777, https://arxiv.org/abs/2203.14777. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Uniform

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Synthetic Benchmark Distributions (Section 4.1, Equations 3 and 4)

This module formalizes the two synthetic benchmark probability distributions of Section 4.1
(`sec:datasets`, Equations 3 and 4) of Amato, Lo Bosco, and Giancarlo (`arXiv:2203.14777`),
reusing `Mathlib.Probability.Distributions.Uniform` and
`Mathlib.Probability.Distributions.Gaussian.Real`, proved unconditionally under standard Lean
axioms.

## Main definitions

* `uniA`, `uniB`, `uniPDF`: the synthetic uniform benchmark domain `[1, 2^{63} - 1]` and Equation 3
  density `U(x, a, b)` (`main.tex:296-303`).
* `logNormalLaw` and `repairedLogNormalPDF`: canonical log-normal law
  `(ProbabilityTheory.gaussianReal μ v).map Real.exp` and its probability density
  `x⁻¹ * gaussianPDFReal μ σ² (ln x)` (`main.tex:306-309`).
* `printedLogNormalPDF`: literal Equation 4 formula `exp(-(ln x - μ)² / (2 σ²)) / (x √2 π σ)`
  as printed in `main.tex:307`.

## Main results

* `uniPDF_eq_toReal_uniformPDF` and `integral_uniPDF_eq_one`: `U(x, a, b)` equals
  `(MeasureTheory.pdf.uniformPDF (Set.Icc a b) x volume).toReal` pointwise and integrates to `1`
  for all `a < b` (including `uniA < uniB`).
* `repairedLogNormalPDF_eq_formula` and `integral_repairedLogNormalPDF_eq_one`: the repaired
  log-normal PDF with `√(2 π)` integrates to `1` for all `σ > 0`.
* `printedLogNormalPDF_eq_inv_sqrt_pi_mul` and `integral_printedLogNormalPDF_ne_one`: formalization
  note showing that the literal printed denominator `x √2 π σ` in Equation 4 (`main.tex:307`)
  integrates to `(√π)⁻¹ ≠ 1` rather than `1`.
* `logNormal_std_moments_ne_params`: formalization note verifying that for the standard log-normal
  parameters `μ = 0, σ = 1` (`main.tex:309`), the distribution mean is `e^{1/2} ≠ 0` and variance
  is `(e - 1) e ≠ 1` (while `μ` and `σ²` are the mean and variance of the underlying normal `ln X`).
-/

public section

namespace Papers.arxiv_2203_14777

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- Lower endpoint `a = 1` of the synthetic `Uni` dataset (`main.tex:291, 303`). -/
noncomputable def uniA : ℝ := 1

/-- Upper endpoint `b = 2^{63} - 1` (`r = 64`) of the synthetic `Uni` dataset
(`main.tex:291, 303`). -/
noncomputable def uniB : ℝ := ((2 ^ 63 - 1 : ℕ) : ℝ)

/-- `uniB` equals `(2 : ℝ) ^ 63 - 1`. -/
theorem uniB_eq : uniB = (2 : ℝ) ^ 63 - 1 := by
  unfold uniB
  norm_num

/-- Literal Equation 3 uniform density `U(x, a, b)` supported on `[a, b]` (`main.tex:296-302`). -/
noncomputable def uniPDF (a b x : ℝ) : ℝ :=
  if x ∈ Set.Icc a b then (b - a)⁻¹ else 0

/-- Canonical log-normal distribution with underlying normal `𝒩(μ, v)` via pushforward under
`Real.exp` (`main.tex:305-309`). -/
noncomputable def logNormalLaw (μ : ℝ) (v : ℝ≥0) : Measure ℝ :=
  (gaussianReal μ v).map Real.exp

/-- Canonical log-normal probability density on `(0, ∞)` for location `μ` and scale `σ`
(`main.tex:306-309`). -/
noncomputable def repairedLogNormalPDF (μ σ x : ℝ) : ℝ :=
  if 0 < x then x⁻¹ * gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ (Real.log x) else 0

/-- Literal Equation 4 formula as printed in `main.tex:307`, with denominator `x √2 π σ` instead of
`x √(2 π) σ` (supported on `x > 0`). -/
noncomputable def printedLogNormalPDF (μ σ x : ℝ) : ℝ :=
  if 0 < x then
    Real.exp (-(Real.log x - μ) ^ 2 / (2 * σ ^ 2)) / (x * √2 * Real.pi * σ)
  else
    0

/-- `uniA < uniB` holds for the synthetic `Uni` dataset (`1 < 2^{63} - 1`). -/
theorem uniA_lt_uniB : uniA < uniB := by
  unfold uniA uniB
  norm_num

/-- Equation 3 (`uniPDF a b`) agrees pointwise with Mathlib's `MeasureTheory.pdf.uniformPDF` on
`Set.Icc a b` for all `a < b`. -/
theorem uniPDF_eq_toReal_uniformPDF {a b : ℝ} (hab : a < b) (x : ℝ) :
    uniPDF a b x = (MeasureTheory.pdf.uniformPDF (Set.Icc a b) x volume).toReal := by
  have hsub : 0 ≤ b - a := sub_nonneg.mpr hab.le
  rw [MeasureTheory.pdf.uniformPDF_ite, Real.volume_Icc, uniPDF]
  split_ifs
  · rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hsub]
  · simp

/-- Equation 3 (`uniPDF a b`) integrates to `1` on `ℝ` for every `a < b` (`main.tex:296-302`). -/
theorem integral_uniPDF_eq_one {a b : ℝ} (hab : a < b) :
    ∫ x : ℝ, uniPDF a b x = 1 := by
  have hind : uniPDF a b = Set.indicator (Set.Icc a b) (fun _ ↦ (b - a)⁻¹) := by
    funext x
    simp [uniPDF, Set.indicator]
  rw [hind, integral_indicator_const _ measurableSet_Icc]
  have hsub : 0 < b - a := sub_pos.mpr hab
  rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal hsub.le, smul_eq_mul,
    mul_inv_cancel₀ hsub.ne']

/-- Concrete instantiation for the synthetic `Uni` dataset (`a = 1`, `b = 2^{63} - 1`):
`uniPDF uniA uniB` integrates to `1` and the conditioned Lebesgue measure on `[uniA, uniB]` is a
probability measure (`main.tex:295-303`). -/
theorem uni_dataset_isProbability :
    (∫ x : ℝ, uniPDF uniA uniB x = 1) ∧
      IsProbabilityMeasure (ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc uniA uniB)) := by
  refine ⟨integral_uniPDF_eq_one uniA_lt_uniB, ?_⟩
  have hsub : 0 < uniB - uniA := sub_pos.mpr uniA_lt_uniB
  have hne0 : (volume : Measure ℝ) (Set.Icc uniA uniB) ≠ 0 := by
    rw [Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr hsub).ne'
  have hnetop : (volume : Measure ℝ) (Set.Icc uniA uniB) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  exact (MeasureTheory.pdf.IsUniform.cond (μ := (volume : Measure ℝ))
    (s := Set.Icc uniA uniB)).isProbabilityMeasure hne0 hnetop

/-- `logNormalLaw μ v` is a probability measure for every `μ` and `v`. -/
theorem isProbabilityMeasure_logNormalLaw (μ : ℝ) (v : ℝ≥0) :
    IsProbabilityMeasure (logNormalLaw μ v) :=
  ⟨by rw [logNormalLaw, Measure.map_apply Real.measurable_exp MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Closed-form formula for the repaired log-normal PDF with `√(2 π)` on `x > 0` for `σ > 0`. -/
theorem repairedLogNormalPDF_eq_formula {μ σ x : ℝ} (hσ : 0 < σ) (hx : 0 < x) :
    repairedLogNormalPDF μ σ x =
      Real.exp (-(Real.log x - μ) ^ 2 / (2 * σ ^ 2)) / (x * √(2 * Real.pi) * σ) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hdef : repairedLogNormalPDF μ σ x = x⁻¹ * gaussianPDFReal μ v (Real.log x) := by
    simp only [repairedLogNormalPDF, hx, ↓reduceIte, v]
  rw [hdef, gaussianPDFReal_def]
  have hsqrt : √(2 * Real.pi * (v : ℝ)) = √(2 * Real.pi) * σ := by
    change √(2 * Real.pi * σ ^ 2) = √(2 * Real.pi) * σ
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  rw [hsqrt]
  change x⁻¹ * ((√(2 * Real.pi) * σ)⁻¹ * Real.exp (-(Real.log x - μ) ^ 2 / (2 * σ ^ 2))) =
    Real.exp (-(Real.log x - μ) ^ 2 / (2 * σ ^ 2)) / (x * √(2 * Real.pi) * σ)
  ring

/-- The repaired log-normal PDF integrates to `1` over `ℝ` for every `σ > 0` (by exponential
change of variables `MeasureTheory.integral_comp_exp` and
`ProbabilityTheory.integral_gaussianPDFReal_eq_one`). -/
theorem integral_repairedLogNormalPDF_eq_one (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : ℝ, repairedLogNormalPDF μ σ x = 1 := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro h0
    have hsq : σ ^ 2 = 0 := congrArg NNReal.toReal h0
    exact hσ.ne' (sq_eq_zero_iff.mp hsq)
  have hind : repairedLogNormalPDF μ σ =
      Set.indicator (Set.Ioi 0) (repairedLogNormalPDF μ σ) := by
    funext x
    by_cases hx : 0 < x
    · simp [Set.indicator_of_mem (Set.mem_Ioi.mpr hx)]
    · simp [repairedLogNormalPDF, hx]
  rw [hind, integral_indicator measurableSet_Ioi, ← MeasureTheory.integral_comp_exp]
  have hcomp : (fun u : ℝ ↦ Real.exp u • repairedLogNormalPDF μ σ (Real.exp u)) =
      gaussianPDFReal μ v := by
    funext u
    simp only [smul_eq_mul, repairedLogNormalPDF, Real.exp_pos, ↓reduceIte, Real.log_exp]
    rw [← mul_assoc, mul_inv_cancel₀ (Real.exp_pos u).ne', one_mul]
  rw [hcomp, integral_gaussianPDFReal_eq_one μ hv]

/-- Exact scaling relation between the literal printed Equation 4 formula (`main.tex:307`) and the
canonical log-normal PDF: the missing square-root bracket around `π` multiplies the density by
`(√π)⁻¹` everywhere. -/
theorem printedLogNormalPDF_eq_inv_sqrt_pi_mul (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    printedLogNormalPDF μ σ x = (√Real.pi)⁻¹ * repairedLogNormalPDF μ σ x := by
  by_cases hx : 0 < x
  · rw [repairedLogNormalPDF_eq_formula hσ hx]
    simp only [printedLogNormalPDF, hx, ↓reduceIte]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsqrt_pi : 0 < √Real.pi := Real.sqrt_pos.mpr hpi
    have h2pi : √(2 * Real.pi) = √2 * √Real.pi := Real.sqrt_mul (by norm_num) Real.pi
    rw [h2pi]
    have hpi_sq : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt hpi.le
    field_simp [hsqrt_pi.ne', hpi.ne', hx.ne', hσ.ne']
    nlinarith [hpi_sq]
  · simp only [printedLogNormalPDF, repairedLogNormalPDF, hx, ↓reduceIte, mul_zero]

/-- Formalization Note (`main.tex:307`, Equation 4): the literal printed formula
`exp(-(ln x - μ)² / (2 σ²)) / (x √2 π σ)` integrates to `(√π)⁻¹ ≠ 1` rather than `1`. -/
theorem integral_printedLogNormalPDF_ne_one (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (∫ x : ℝ, printedLogNormalPDF μ σ x = (√Real.pi)⁻¹) ∧
      ∫ x : ℝ, printedLogNormalPDF μ σ x ≠ 1 := by
  have heq : (fun x ↦ printedLogNormalPDF μ σ x) =
      fun x ↦ (√Real.pi)⁻¹ * repairedLogNormalPDF μ σ x :=
    funext (printedLogNormalPDF_eq_inv_sqrt_pi_mul μ hσ)
  have hint : ∫ x : ℝ, printedLogNormalPDF μ σ x = (√Real.pi)⁻¹ := by
    rw [heq, integral_const_mul, integral_repairedLogNormalPDF_eq_one μ hσ, mul_one]
  refine ⟨hint, ?_⟩
  rw [hint]
  intro h1
  have hsqrt_eq : √Real.pi = 1 := inv_eq_one.mp h1
  have hpi_eq : Real.pi = 1 := by
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) hsqrt_eq
    simpa [Real.sq_sqrt Real.pi_pos.le] using hsq
  linarith [Real.pi_gt_three]

/-- Formalization Note (`main.tex:309`): for the `Logn` parameter setting `μ = 0`, `σ = 1`
(`logNormalLaw 0 1`), the mean of the log-normal distribution is `e^{1/2} ≠ 0` and its variance
`∫ (x - e^{1/2})²` is `(e - 1) e ≠ 1` (whereas `μ = 0` and `σ² = 1` are the mean and variance of
`ln X`). -/
theorem logNormal_std_moments_ne_params :
    (∫ x, x ∂logNormalLaw 0 1 = Real.exp (1 / 2)) ∧
      (∫ x, x ∂logNormalLaw 0 1 ≠ 0) ∧
      (∫ x, (x - Real.exp (1 / 2)) ^ 2 ∂logNormalLaw 0 1 = (Real.exp 1 - 1) * Real.exp 1) ∧
      (∫ x, (x - Real.exp (1 / 2)) ^ 2 ∂logNormalLaw 0 1 ≠ 1) := by
  have hmgf1 : ∫ u : ℝ, Real.exp u ∂gaussianReal 0 1 = Real.exp (1 / 2) := by
    have h := congrFun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))) 1
    simpa [mgf] using h
  have hmgf2 : ∫ u : ℝ, Real.exp (2 * u) ∂gaussianReal 0 1 = Real.exp 2 := by
    have h := congrFun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))) 2
    have h2 : (2 : ℝ) ^ 2 / 2 = 2 := by norm_num
    simpa [mgf, h2] using h
  have hint1 : Integrable (fun u : ℝ ↦ Real.exp u) (gaussianReal 0 1) := by
    have h := integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) 1
    simpa using h
  have hint2 : Integrable (fun u : ℝ ↦ Real.exp (2 * u)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) 2
  have hmean : ∫ x, x ∂logNormalLaw 0 1 = Real.exp (1 / 2) := by
    have hmap := integral_map Real.measurable_exp.aemeasurable
      (aestronglyMeasurable_id (μ := logNormalLaw 0 1))
    exact hmap.trans hmgf1
  have hvar : ∫ x, (x - Real.exp (1 / 2)) ^ 2 ∂logNormalLaw 0 1 =
      (Real.exp 1 - 1) * Real.exp 1 := by
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (x - Real.exp (1 / 2)) ^ 2)
        (logNormalLaw 0 1) :=
      ((continuous_id.sub continuous_const).pow 2).aestronglyMeasurable
    rw [logNormalLaw, integral_map Real.measurable_exp.aemeasurable hmeas]
    have hexpand : (fun u : ℝ ↦ (Real.exp u - Real.exp (1 / 2)) ^ 2) =
        fun u ↦ Real.exp (2 * u) + (-2 * Real.exp (1 / 2)) * Real.exp u +
          Real.exp (1 / 2) ^ 2 := by
      funext u
      have hsq : Real.exp u ^ 2 = Real.exp (2 * u) := by
        rw [sq, ← Real.exp_add]
        ring_nf
      linear_combination hsq
    have hint12 : Integrable
        (fun u : ℝ ↦ Real.exp (2 * u) + (-2 * Real.exp (1 / 2)) * Real.exp u)
        (gaussianReal 0 1) :=
      hint2.add (hint1.const_mul _)
    rw [hexpand, integral_add hint12 (integrable_const _),
      integral_add hint2 (hint1.const_mul _), integral_const_mul, hmgf2, hmgf1, integral_const]
    have hprob : (gaussianReal (0 : ℝ) 1).real Set.univ = 1 := by
      rw [Measure.real_def, measure_univ, ENNReal.toReal_one]
    rw [hprob, smul_eq_mul, one_mul]
    have he1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]
      norm_num
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    linarith [he1, he2]
  have hexp_pos : 0 < Real.exp (1 / 2) := Real.exp_pos _
  have hexp1_gt : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
    linarith
  have hvar_gt : (1 : ℝ) < (Real.exp 1 - 1) * Real.exp 1 := by nlinarith
  exact ⟨hmean, by linarith, hvar, by linarith⟩

end Papers.arxiv_2203_14777

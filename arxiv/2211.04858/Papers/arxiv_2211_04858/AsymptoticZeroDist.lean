module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Walter Van Assche, Thomas Wolfs, "Multiple orthogonal polynomials associated with the exponential
integral", arXiv:2211.04858, https://arxiv.org/abs/2211.04858 (Stud. Appl. Math. 151 (2023),
no. 2, 411-449, DOI: 10.1111/sapm.12608). Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Probability.SpikedSampleCovariance.MarchenkoPastur
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2211_04858.AsymptoticZeroDistCube
public import Papers.arxiv_2211_04858.EmpiricalZeroMeasure
public import TauCeti.Probability.Distributions.MarchenkoPastur.Basic

import PaperLib.Analysis.Real.CardanoCubic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Sequences
import TauCeti.Basic.Complex.OfRealSub
import TauCeti.MeasureTheory.Measure.ResolventTransform.Atoms
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion
import TauCeti.MeasureTheory.Measure.ResolventTransform.WeakConvergence
import TauCeti.Probability.Distributions.MarchenkoPastur.ResolventTransform

/-!
# Asymptotic Zero Distribution (`II_AZD`) and Marchenko–Pastur Bridge

Formalizes Theorem `\label{II_AZD}` (lines 703–735) of Section 3.4.2 (*Asymptotic zero
distribution and largest zero*) of Van Assche and Wolfs, *"Multiple orthogonal polynomials
associated with the exponential integral"* (`arXiv:2211.04858`), proved under standard Lean axioms:

1. **Asymptotic zero measure `azdMeasure` and Laguerre bridge**: defines `azdMeasure q₁ q₂`,
   identifies `azdDensity 1 0` with `ProbabilityTheory.marchenkoPasturDensity 1` and
   `azdMeasure 1 0` with `TauCeti.Probability.marchenkoPastur 1`, and proves uniqueness of weak
   limits at `(1, 0)`.
2. **Stieltjes–Perron uniqueness for `0 < q₂`**: proves uniform resolvent bounds away from `0`,
   zero point masses everywhere on `ℝ`, vanishing outside `(0, c_{q₁, q₂})` via the 3-real-root
   regime, and pointwise Stieltjes inversion on `(0, c_{q₁, q₂})` via algebraic perturbation away
   from the negative real root `s₀ < 0`.
3. **Probability measure and full-sequence `II_AZD`**: proves `IsProbabilityMeasure (azdMeasure)`
   and `∫ x, azdDensity q₁ q₂ x = 1` via an explicit sequence, packages `azdProbMeasure`, and
   proves full-sequence weak convergence via Prokhorov compactness.

## Main declarations

* `azdMeasure`, `azdMeasure_compl_Icc_eq_zero`, `azdDensity_one_zero_eq_sqrt_div`,
  `azdDensity_one_zero_eq_marchenkoPasturDensity`, `azdMeasure_one_zero_eq_marchenkoPastur`.
* `isProbabilityMeasure_azdMeasure`, `integral_azdDensity_eq_one`, `azdProbMeasure`,
  `tendsto_typeIIEmpiricalProbMeasure`, `resolventTransform_azdMeasure_cubic_eq`.

## Source correspondence

* `MOP_ExpInt_Rev.tex` (`arXiv:2211.04858`):
  - Section 3.4.2, Lemma `\label{II_alg_eq}` (lines 680–682):
    `resolventTransform_azdMeasure_cubic_eq`.
  - Section 3.4.2, Theorem `\label{II_AZD}` (lines 703–729): `azdMeasure`,
    `azdMeasure_compl_Icc_eq_zero`, `azdProbMeasure`, `isProbabilityMeasure_azdMeasure`,
    `integral_azdDensity_eq_one`, `tendsto_typeIIEmpiricalProbMeasure`.
  - Section 3.4.2, Laguerre case (lines 732–735): `azdDensity_one_zero_eq_sqrt_div`,
    `azdDensity_one_zero_eq_marchenkoPasturDensity`, `azdMeasure_one_zero_eq_marchenkoPastur`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_04858

open Complex Filter Finset MeasureTheory Polynomial Set
open scoped ENNReal Topology

/-! ### 1. Asymptotic Zero Measure and the `(1, 0)` Marchenko–Pastur Bridge (Lines 732–735) -/

section MeasureAndMarchenkoPastur

/-- The asymptotic zero distribution measure `u(x; q₁, q₂) dx` on `ℝ`. -/
def azdMeasure (q₁ q₂ : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (azdDensity q₁ q₂ x))

/-- Definitional expansion of `azdMeasure`. -/
theorem azdMeasure_def (q₁ q₂ : ℝ) :
    azdMeasure q₁ q₂ = volume.withDensity (fun x ↦ ENNReal.ofReal (azdDensity q₁ q₂ x)) := by
  rfl

/-- **Support of `azdMeasure q₁ q₂`**: the complement `(Set.Icc 0 (azdUpperEndpoint q₁ q₂))ᶜ` has
zero `azdMeasure` mass. -/
theorem azdMeasure_compl_Icc_eq_zero (q₁ q₂ : ℝ) :
    azdMeasure q₁ q₂ (Set.Icc 0 (azdUpperEndpoint q₁ q₂))ᶜ = 0 := by
  refine measure_mono_null (Set.compl_subset_compl.mpr Set.Ioo_subset_Icc_self) ?_
  rw [azdMeasure_def, withDensity_apply _ measurableSet_Ioo.compl]
  have h0 : ∫⁻ x in (Set.Ioo (0 : ℝ) (azdUpperEndpoint q₁ q₂))ᶜ,
        ENNReal.ofReal (azdDensity q₁ q₂ x) =
      ∫⁻ _ in (Set.Ioo (0 : ℝ) (azdUpperEndpoint q₁ q₂))ᶜ, (0 : ℝ≥0∞) :=
    setLIntegral_congr_fun measurableSet_Ioo.compl fun x hx ↦ by
      rw [azdDensity_eq_zero_of_notMem hx, ENNReal.ofReal_zero]
  rw [h0, lintegral_zero]

/-- Explicit radical formula for `azdDensity 1 0 x` on `Ioo 0 4` (line 733). -/
theorem azdDensity_one_zero_eq_sqrt_div {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 4) :
    azdDensity 1 0 x = √(4 - x) / (2 * Real.pi * √x) := by
  have hmem : x ∈ Set.Ioo (0 : ℝ) (azdUpperEndpoint 1 0) := by
    rwa [azdUpperEndpoint_eq_four]
  rw [azdDensity_def, ite_eq_left hmem]
  set a : ℝ := Real.signedCbrt (azdRadicandPlus 1 0 x)
  set b : ℝ := Real.signedCbrt (azdRadicandMinus 1 0 x)
  set u : ℝ := a - b
  set v : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3) * √3 * x ^ ((1 : ℝ) / 6) * √(4 - x)
  have hx0 : 0 < x := hx.1
  have h4x : 0 < 4 - x := sub_pos.mpr hx.2
  have hQ_eq : azdQuad 1 0 x = x * (4 - x) := by rw [azdQuad_def]; ring
  have hQ_pos : 0 < azdQuad 1 0 x := by rw [hQ_eq]; positivity
  have hdiff3 : a ^ 3 - b ^ 3 = 6 * √3 * √(x * (4 - x)) := by
    rw [show a ^ 3 = azdRadicandPlus 1 0 x from Real.signedCbrt_pow_three _,
      show b ^ 3 = azdRadicandMinus 1 0 x from Real.signedCbrt_pow_three _,
      azdRadicandPlus_def, azdRadicandMinus_def, hQ_eq]
    ring
  have hab : a * b = Real.signedCbrt (4 * x) * (x - 3) := by
    calc a * b = Real.signedCbrt (azdRadicandPlus 1 0 x * azdRadicandMinus 1 0 x) :=
          (Real.signedCbrt_mul _ _).symm
      _ = Real.signedCbrt (4 * x * (x - 3 * 1) ^ 3) := by
          rw [azdRadicandPlus_mul_minus (by norm_num) hQ_pos.le]
      _ = Real.signedCbrt (4 * x) * Real.signedCbrt ((x - 3) ^ 3) := by
          rw [mul_one, Real.signedCbrt_mul]
      _ = Real.signedCbrt (4 * x) * (x - 3) := by rw [Real.signedCbrt_cube]
  have h2_3 : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hx6_3 : (x ^ ((1 : ℝ) / 6)) ^ 3 = x ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have hsqrt_x : x ^ ((1 : ℝ) / 2) = √x := (Real.sqrt_eq_rpow x).symm
  have h3_3 : (√(3 : ℝ)) ^ 3 = 3 * √3 := by
    calc (√(3 : ℝ)) ^ 3 = √(3 : ℝ) ^ 2 * √3 := by ring
      _ = 3 * √3 := by rw [Real.sq_sqrt (by norm_num)]
  have h4x_3 : (√(4 - x)) ^ 3 = (4 - x) * √(4 - x) := by
    calc (√(4 - x)) ^ 3 = √(4 - x) ^ 2 * √(4 - x) := by ring
      _ = (4 - x) * √(4 - x) := by rw [Real.sq_sqrt h4x.le]
  have hv3 : v ^ 3 = 6 * √3 * √(x * (4 - x)) * (4 - x) := by
    calc v ^ 3 = ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 * (√(3 : ℝ)) ^ 3 * (x ^ ((1 : ℝ) / 6)) ^ 3 *
          (√(4 - x)) ^ 3 := by dsimp only [v]; ring
      _ = 2 * (3 * √3) * √x * ((4 - x) * √(4 - x)) := by
          rw [h2_3, h3_3, hx6_3, hsqrt_x, h4x_3]
      _ = 6 * √3 * (√x * √(4 - x)) * (4 - x) := by ring
      _ = 6 * √3 * √(x * (4 - x)) * (4 - x) := by rw [← Real.sqrt_mul hx0.le]
  have h4x_cbrt : Real.signedCbrt (4 * x) =
      ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 * (x ^ ((1 : ℝ) / 6)) ^ 2 := by
    have h4 : Real.signedCbrt (4 : ℝ) = ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := by
      rw [Real.signedCbrt_of_nonneg (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      ring_nf
    have hx3 : Real.signedCbrt x = (x ^ ((1 : ℝ) / 6)) ^ 2 := by
      rw [Real.signedCbrt_of_nonneg hx0.le, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      ring_nf
    rw [Real.signedCbrt_mul, h4, hx3]
  have h3abv : 3 * (a * b) * v = 6 * √3 * √(x * (4 - x)) * (x - 3) := by
    rw [hab, h4x_cbrt]
    calc 3 * (((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 * (x ^ ((1 : ℝ) / 6)) ^ 2 * (x - 3)) * v
        = 3 * (((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 * √3 * (x ^ ((1 : ℝ) / 6)) ^ 3 *
            √(4 - x) * (x - 3)) := by dsimp only [v]; ring
      _ = 3 * (2 * √3 * √x * √(4 - x) * (x - 3)) := by rw [h2_3, hx6_3, hsqrt_x]
      _ = 6 * √3 * (√x * √(4 - x)) * (x - 3) := by ring
      _ = 6 * √3 * √(x * (4 - x)) * (x - 3) := by rw [← Real.sqrt_mul hx0.le]
  have hv_cubic : v ^ 3 + 3 * (a * b) * v = a ^ 3 - b ^ 3 := by rw [hv3, h3abv, hdiff3]; ring
  have hu_cubic : u ^ 3 + 3 * (a * b) * u = a ^ 3 - b ^ 3 := by dsimp only [u]; ring
  have hfac : (u - v) * (a ^ 2 + a * b + b ^ 2 + u * v + v ^ 2) = 0 := by
    linear_combination hu_cubic - hv_cubic
  have hb_neg : b < 0 :=
    Real.signedCbrt_neg_iff.mpr (azdRadicandMinus_neg_of_mem_Ioo le_rfl (by norm_num) hmem)
  have hu_pos : 0 < u := sub_pos.mpr (Real.strictMono_signedCbrt (by
    rw [azdRadicandMinus_def, azdRadicandPlus_def]
    have h3s : 0 < √(3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have hQs : 0 < √(azdQuad 1 0 x) := Real.sqrt_pos.mpr hQ_pos
    linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 3) h3s) hQs]))
  have hv_pos : 0 < v := by positivity
  have hpos_fac : 0 < a ^ 2 + a * b + b ^ 2 + u * v + v ^ 2 := by
    nlinarith [sq_nonneg (a + b / 2), sq_pos_of_neg hb_neg, mul_pos hu_pos hv_pos,
      sq_pos_of_pos hv_pos]
  have huv : u = v := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hpos_fac.ne')
  have h24 : (2 : ℝ) ^ ((4 : ℝ) / 3) = 2 * (2 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [show (4 : ℝ) / 3 = 1 + (1 : ℝ) / 3 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_one]
  have hx23 : x ^ ((2 : ℝ) / 3) = √x * x ^ ((1 : ℝ) / 6) := by
    rw [← hsqrt_x, ← Real.rpow_add hx0]; norm_num
  have h21_pos : (0 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
  have hx6_pos : 0 < x ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hx0 _
  have h3_pos : 0 < √(3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsx_pos : 0 < √x := Real.sqrt_pos.mpr hx0
  change u / ((2 : ℝ) ^ ((4 : ℝ) / 3) * √3 * Real.pi * x ^ ((2 : ℝ) / 3)) = _
  rw [huv, h24, hx23]
  dsimp only [v]
  field_simp [h21_pos.ne', hx6_pos.ne', h3_pos.ne', hpi_pos.ne', hsx_pos.ne']

/-- Global pointwise identification
`azdDensity 1 0 = ProbabilityTheory.marchenkoPasturDensity 1`. -/
theorem azdDensity_one_zero_eq_marchenkoPasturDensity (x : ℝ) :
    azdDensity 1 0 x = ProbabilityTheory.marchenkoPasturDensity 1 x := by
  have hlow : ProbabilityTheory.marchenkoPasturLowerEdge 1 = 0 := by
    rw [ProbabilityTheory.marchenkoPasturLowerEdge_def]; norm_num
  have hupp : ProbabilityTheory.marchenkoPasturUpperEdge 1 = 4 := by
    rw [ProbabilityTheory.marchenkoPasturUpperEdge_def]; norm_num
  by_cases hx : x ∈ Set.Ioo (0 : ℝ) 4
  · have hmem : x ∈ Set.Ioo (ProbabilityTheory.marchenkoPasturLowerEdge 1)
        (ProbabilityTheory.marchenkoPasturUpperEdge 1) := by rwa [hlow, hupp]
    rw [azdDensity_one_zero_eq_sqrt_div hx,
      ProbabilityTheory.marchenkoPasturDensity_of_mem_Ioo zero_lt_one hmem, hlow, hupp]
    have hsx : √x ≠ 0 := (Real.sqrt_pos.mpr hx.1).ne'
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    calc √(4 - x) / (2 * Real.pi * √x)
        = (√x * √(4 - x)) / (2 * Real.pi * 1 * (√x * √x)) := by
          field_simp [hsx, hpi]
      _ = √((x - 0) * (4 - x)) / (2 * Real.pi * 1 * x) := by
          rw [sub_zero, Real.sqrt_mul hx.1.le, Real.mul_self_sqrt hx.1.le]
  · have hx1 : x ∉ Set.Ioo (0 : ℝ) (azdUpperEndpoint 1 0) := by rwa [azdUpperEndpoint_eq_four]
    have hx2 : x ∉ Set.Ioo (ProbabilityTheory.marchenkoPasturLowerEdge 1)
        (ProbabilityTheory.marchenkoPasturUpperEdge 1) := by rwa [hlow, hupp]
    rw [azdDensity_eq_zero_of_notMem hx1,
      ProbabilityTheory.marchenkoPasturDensity_of_notMem_Ioo hx2]

/-- At `(q₁, q₂) = (1, 0)`, `azdMeasure 1 0` equals `TauCeti.Probability.marchenkoPastur 1`. -/
theorem azdMeasure_one_zero_eq_marchenkoPastur :
    azdMeasure 1 0 = TauCeti.Probability.marchenkoPastur 1 := by
  have hmp := ProbabilityTheory.marchenkoPasturMeasure_of_pos (γ := 1) zero_lt_one
  rw [show max (0 : ℝ) (1 - (1 : ℝ)⁻¹) = 0 by norm_num, ENNReal.ofReal_zero, zero_smul,
    zero_add] at hmp
  rw [azdMeasure_def, funext azdDensity_one_zero_eq_marchenkoPasturDensity, ← hmp,
    ProbabilityTheory.marchenkoPasturMeasure_eq_marchenkoPastur (γ := 1) zero_le_one]
  rfl

/-- Uniqueness of weak limits in the Laguerre case `(q₁, q₂) = (1, 0)` (lines 698–700). -/
theorem eq_marchenkoPastur_one_of_tendsto {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    (nSeq : ℕ → ℕ × ℕ) (hN : Tendsto (fun k ↦ (nSeq k).1 + (nSeq k).2) atTop atTop)
    (hq₁ : Tendsto (fun k ↦ ((nSeq k).1 : ℝ) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ))
      atTop (𝓝 1))
    (hq₂ : Tendsto (fun k ↦ ((nSeq k).2 : ℝ) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ))
      atTop (𝓝 0))
    (hmn : ∀ᶠ k in atTop, (nSeq k).2 ≤ (nSeq k).1 + 1) {μ : ProbabilityMeasure ℝ}
    (hμ : Tendsto (fun k ↦ typeIIEmpiricalProbMeasure α ν (nSeq k).1 (nSeq k).2) atTop (𝓝 μ)) :
    (μ : Measure ℝ) = TauCeti.Probability.marchenkoPastur 1 := by
  refine Measure.ext_of_resolventTransform fun z hz ↦ ?_
  have hquad := resolventTransform_subseq_quadratic_eq_laguerre hα hαν nSeq hN hq₁ hq₂ hmn hμ
    (Complex.notMem_image_ofReal_of_im_ne_zero hz.ne')
  set w : ℂ := resolventTransform (μ : Measure ℝ) z
  have hw_im : 0 < w.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
  change z * (-w) ^ 2 - z * (-w) + 1 = 0 at hquad
  have hmp_eq : (((1 : NNReal) : ℝ) : ℂ) * z * (w * w) +
      (z + (((1 : NNReal) : ℝ) : ℂ) - 1) * w + 1 = 0 := by
    simp only [NNReal.coe_one, Complex.ofReal_one]
    linear_combination hquad
  exact (TauCeti.Probability.eq_resolventTransform_marchenkoPastur_iff (y := 1) hz).mpr
    ⟨hw_im, hmp_eq⟩

end MeasureAndMarchenkoPastur

/-! ### 2. Cubic Roots, Perturbation Bound, and Stieltjes Inversion (`0 < q₂`) -/

section StieltjesInversion

private lemma norm_resolventTransform_le_of_cubic {μ : ProbabilityMeasure ℝ} {q₁ q₂ : ℝ}
    (hcubic : ∀ z : ℂ, z ∉ ((↑) : ℝ → ℂ) '' Set.Icc (0 : ℝ) 4 →
      let S := -resolventTransform (μ : Measure ℝ) z
      z ^ 2 * S ^ 3 - z ^ 2 * S ^ 2 + (q₁ : ℂ) * z * S + (q₂ : ℂ) = 0)
    {x η : ℝ} (hx : x ≠ 0) (hη : 0 < η) :
    ‖resolventTransform (μ : Measure ℝ) ((x : ℂ) + η * I)‖ ≤
      1 + |q₁| / |x| + |q₂| / x ^ 2 := by
  set z : ℂ := (x : ℂ) + η * I
  set S : ℂ := -resolventTransform (μ : Measure ℝ) z
  have heq := hcubic z (Complex.notMem_image_ofReal_of_im_ne_zero (by simpa [z] using hη.ne'))
  change z ^ 2 * S ^ 3 - z ^ 2 * S ^ 2 + (q₁ : ℂ) * z * S + (q₂ : ℂ) = 0 at heq
  rw [show ‖resolventTransform (μ : Measure ℝ) z‖ = ‖S‖ by simp [S]]
  by_cases hS1 : ‖S‖ ≤ 1
  · have h1 : 0 ≤ |q₁| / |x| := by positivity
    have h2 : 0 ≤ |q₂| / x ^ 2 := by positivity
    linarith
  · push Not at hS1
    have hS0 : S ≠ 0 := fun h ↦ by simp [h] at hS1; linarith
    have hzre : z.re = x := by simp [z]
    have hx_le_z : |x| ≤ ‖z‖ := hzre ▸ Complex.abs_re_le_norm z
    have hz0 : z ≠ 0 := fun h ↦ hx (by simpa [z] using congrArg Complex.re h)
    have hS_eq : S = 1 - ((q₁ : ℂ) / z) * S⁻¹ - ((q₂ : ℂ) / z ^ 2) * (S ^ 2)⁻¹ := by
      field_simp [hz0, hS0]; linear_combination heq
    have hq1_le : ‖(q₁ : ℂ) / z‖ ≤ |q₁| / |x| := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
      exact div_le_div_of_nonneg_left (abs_nonneg q₁) (abs_pos.mpr hx) hx_le_z
    have hq2_le : ‖(q₂ : ℂ) / z ^ 2‖ ≤ |q₂| / x ^ 2 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow, ← sq_abs x]
      exact div_le_div_of_nonneg_left (abs_nonneg q₂) (sq_pos_of_ne_zero (abs_ne_zero.mpr hx))
        (pow_le_pow_left₀ (abs_nonneg x) hx_le_z 2)
    have hSinv : ‖S⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hS1.le
    have hS2inv : ‖(S ^ 2)⁻¹‖ ≤ 1 := by
      rw [norm_inv, norm_pow]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hS1.le)
    calc ‖S‖ = ‖1 - ((q₁ : ℂ) / z) * S⁻¹ - ((q₂ : ℂ) / z ^ 2) * (S ^ 2)⁻¹‖ := by
          conv_lhs => rw [hS_eq]
      _ ≤ ‖(1 : ℂ) - ((q₁ : ℂ) / z) * S⁻¹‖ + ‖((q₂ : ℂ) / z ^ 2) * (S ^ 2)⁻¹‖ := norm_sub_le _ _
      _ ≤ (‖(1 : ℂ)‖ + ‖((q₁ : ℂ) / z) * S⁻¹‖) + ‖((q₂ : ℂ) / z ^ 2) * (S ^ 2)⁻¹‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ = 1 + ‖(q₁ : ℂ) / z‖ * ‖S⁻¹‖ + ‖(q₂ : ℂ) / z ^ 2‖ * ‖(S ^ 2)⁻¹‖ := by simp
      _ ≤ 1 + (|q₁| / |x|) * 1 + (|q₂| / x ^ 2) * 1 := by gcongr
      _ = 1 + |q₁| / |x| + |q₂| / x ^ 2 := by ring

private lemma measure_singleton_eq_zero_of_cubic {μ : ProbabilityMeasure ℝ} {q₁ q₂ : ℝ}
    (hcubic : ∀ z : ℂ, z ∉ ((↑) : ℝ → ℂ) '' Set.Icc (0 : ℝ) 4 →
      let S := -resolventTransform (μ : Measure ℝ) z
      z ^ 2 * S ^ 3 - z ^ 2 * S ^ 2 + (q₁ : ℂ) * z * S + (q₂ : ℂ) = 0)
    (x : ℝ) : (μ : Measure ℝ) {x} = 0 := by
  have hreal0 : (μ : Measure ℝ).real {x} = 0 := by
    have htend := tendsto_mul_im_resolventTransform (μ := (μ : Measure ℝ)) x
    have hzero : Tendsto (fun η : ℝ ↦ η * (resolventTransform (μ : Measure ℝ)
        ((x : ℂ) + η * I)).im) (𝓝[>] 0) (𝓝 0) := by
      by_cases hx : x = 0
      · subst hx
        let M : ℝ := 1 + |q₁| + |q₂|
        have hle : ∀ᶠ η : ℝ in 𝓝[>] 0,
            ‖η * (resolventTransform (μ : Measure ℝ) ((0 : ℝ) + η * I)).im‖ ≤
              (η * M) ^ ((1 : ℝ) / 3) := by
          filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
          set z : ℂ := η * I
          set S : ℂ := -resolventTransform (μ : Measure ℝ) z
          set w : ℂ := z * S
          have heq :=
            hcubic z (Complex.notMem_image_ofReal_of_im_ne_zero (by simpa [z] using hη.ne'))
          change z ^ 2 * S ^ 3 - z ^ 2 * S ^ 2 + (q₁ : ℂ) * z * S + (q₂ : ℂ) = 0 at heq
          have hw_cub : w ^ 3 = z * (w ^ 2 - (q₁ : ℂ) * w - (q₂ : ℂ)) := by
            dsimp only [w]; linear_combination z * heq
          have hw_le1 : ‖w‖ ≤ 1 := by
            have hn := norm_resolventTransform_le (μ := (μ : Measure ℝ))
              (z := z) (by rw [show z.im = η by simp [z]]; exact hη.ne')
            rw [probReal_univ, mul_one, show |z.im| = η by simp [z, abs_of_pos hη]] at hn
            calc ‖w‖ = η * ‖resolventTransform (μ : Measure ℝ) z‖ := by
                  simp [w, S, z, abs_of_pos hη]
              _ ≤ η * η⁻¹ := mul_le_mul_of_nonneg_left hn hη.le
              _ = 1 := mul_inv_cancel₀ hη.ne'
          have hw3_le : ‖w‖ ^ 3 ≤ η * M := by
            rw [← norm_pow, hw_cub, norm_mul, show ‖z‖ = η by simp [z, abs_of_pos hη]]
            refine mul_le_mul_of_nonneg_left ?_ hη.le
            calc ‖w ^ 2 - (q₁ : ℂ) * w - (q₂ : ℂ)‖
                ≤ ‖w ^ 2 - (q₁ : ℂ) * w‖ + ‖(q₂ : ℂ)‖ := norm_sub_le _ _
              _ ≤ (‖w ^ 2‖ + ‖(q₁ : ℂ) * w‖) + ‖(q₂ : ℂ)‖ := add_le_add (norm_sub_le _ _) le_rfl
              _ = ‖w‖ ^ 2 + |q₁| * ‖w‖ + |q₂| := by simp
              _ ≤ 1 ^ 2 + |q₁| * 1 + |q₂| := by gcongr
              _ = M := by ring
          have him_le : |η * (resolventTransform (μ : Measure ℝ) ((0 : ℝ) + η * I)).im| ≤
              ‖w‖ := by
            have hre : w.re = η * (resolventTransform (μ : Measure ℝ) z).im := by
              simp [w, S, z, Complex.mul_re]
            rw [show ((0 : ℝ) : ℂ) + η * I = z by simp [z], ← hre]
            exact Complex.abs_re_le_norm w
          have hrpow : ‖w‖ ≤ (η * M) ^ ((1 : ℝ) / 3) := by
            have h1 := Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) 3) hw3_le
              (by norm_num : (0 : ℝ) ≤ 1 / 3)
            have hpow : (‖w‖ ^ 3) ^ ((1 : ℝ) / 3) = ‖w‖ := by
              rw [← Real.rpow_natCast ‖w‖ 3, ← Real.rpow_mul (norm_nonneg _)]
              norm_num
            rwa [hpow] at h1
          exact (Real.norm_eq_abs _ ▸ him_le).trans hrpow
        have hrhs : Tendsto (fun η : ℝ ↦ (η * M) ^ ((1 : ℝ) / 3)) (𝓝[>] 0) (𝓝 0) := by
          have h0 : Tendsto (fun η : ℝ ↦ η * M) (𝓝[>] 0) (𝓝 0) := by
            simpa using ((continuous_mul_const M).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
          simpa [Function.comp_def, Real.zero_rpow (by norm_num : ((1 : ℝ) / 3) ≠ 0)] using
            (Real.continuous_rpow_const
              (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)).continuousAt.tendsto.comp h0
        exact tendsto_zero_iff_norm_tendsto_zero.mpr
          (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
            (Eventually.of_forall fun _ ↦ norm_nonneg _) hle)
      · set M : ℝ := 1 + |q₁| / |x| + |q₂| / x ^ 2
        have hle : ∀ᶠ η : ℝ in 𝓝[>] 0,
            ‖η * (resolventTransform (μ : Measure ℝ) ((x : ℂ) + η * I)).im‖ ≤ η * M := by
          filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos hη]
          exact mul_le_mul_of_nonneg_left
            ((Complex.abs_im_le_norm _).trans (norm_resolventTransform_le_of_cubic hcubic hx hη))
            hη.le
        have hrhs : Tendsto (fun η : ℝ ↦ η * M) (𝓝[>] 0) (𝓝 0) := by
          simpa using ((continuous_mul_const M).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
        exact tendsto_zero_iff_norm_tendsto_zero.mpr
          (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
            (Eventually.of_forall fun _ ↦ norm_nonneg _) hle)
    exact tendsto_nhds_unique htend hzero
  rw [measureReal_def] at hreal0
  exact (ENNReal.toReal_eq_zero_iff _).mp hreal0 |>.resolve_right (measure_ne_top _ _)

private lemma depressedCubic_shift_id (q₁ q₂ x s : ℝ) (hx : x ≠ 0) :
    let p := q₁ / x - 1 / 3
    let q := q₂ / x ^ 2 + q₁ / (3 * x) - 2 / 27
    Real.depressedCubic p q (s - 1 / 3) = s ^ 3 - s ^ 2 + q₁ / x * s + q₂ / x ^ 2 := by
  intro p q; rw [Real.depressedCubic_def]; dsimp only [p, q]; field_simp [hx]; ring

private lemma depressedCubic_shift_idC (q₁ q₂ x : ℝ) (hx : x ≠ 0) (s : ℂ) :
    let p : ℝ := q₁ / x - 1 / 3
    let q : ℝ := q₂ / x ^ 2 + q₁ / (3 * x) - 2 / 27
    (s - 1 / 3) ^ 3 + (p : ℂ) * (s - 1 / 3) + (q : ℂ) =
      s ^ 3 - s ^ 2 + ((q₁ / x : ℝ) : ℂ) * s + ((q₂ / x ^ 2 : ℝ) : ℂ) := by
  intro p q; dsimp only [p, q]; push_cast
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  field_simp [hxc]; ring

private lemma depressedCubicRadicand_eq_azdQuad {q₁ q₂ x : ℝ} (hq : q₁ + q₂ = 1) (hx : x ≠ 0) :
    let p := q₁ / x - 1 / 3
    let q := q₂ / x ^ 2 + q₁ / (3 * x) - 2 / 27
    Real.depressedCubicRadicand p q = azdQuad q₁ q₂ x / (108 * x ^ 4) := by
  intro p q; rw [Real.depressedCubicRadicand_def, azdQuad_def]
  have hq₂ : q₂ = 1 - q₁ := by linarith
  dsimp only [p, q]; rw [hq₂]; field_simp [hx]; ring

private lemma depressedCubic_neg_discriminant_three_roots {p q : ℝ}
    (hΔ : Real.depressedCubicRadicand p q < 0) :
    ∃ t₁ t₂ t₃ : ℝ, t₁ < t₂ ∧ t₂ < t₃ ∧
      ∀ s : ℂ, (s : ℂ) ^ 3 + (p : ℂ) * s + (q : ℂ) = (s - t₁) * (s - t₂) * (s - t₃) := by
  have h4p27q : 4 * p ^ 3 + 27 * q ^ 2 < 0 := by
    rw [Real.depressedCubicRadicand_eq_neg_discriminant_div,
      Real.depressedCubicDiscriminant_def] at hΔ
    linarith
  have hp_neg : p < 0 := by
    by_contra hp0; push Not at hp0
    have : 0 ≤ 4 * p ^ 3 + 27 * q ^ 2 := by positivity
    linarith
  set r : ℝ := √(-p / 3)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr2 : r ^ 2 = -p / 3 := Real.sq_sqrt (by linarith)
  have hp_eq : p = -3 * r ^ 2 := by linarith
  have hq_lt : q ^ 2 < (2 * r ^ 3) ^ 2 := by
    calc q ^ 2 < -4 * p ^ 3 / 27 := by linarith
      _ = (2 * r ^ 3) ^ 2 := by rw [hp_eq]; ring
  obtain ⟨hq_gt, hq_lt'⟩ := abs_lt.mp <|
    (abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) (pow_pos hr_pos 3))) ▸ sq_lt_sq.mp hq_lt
  let f : ℝ → ℝ := Real.depressedCubic p q
  have hf_cont : Continuous f := by
    have hf_eq : f = fun t ↦ t ^ 3 + p * t + q := funext (Real.depressedCubic_def p q)
    rw [hf_eq]; fun_prop
  have hm2r : f (-2 * r) < 0 := by dsimp only [f]; rw [Real.depressedCubic_def, hp_eq]; linarith
  have hmr : 0 < f (-r) := by dsimp only [f]; rw [Real.depressedCubic_def, hp_eq]; linarith
  have hpr : f r < 0 := by dsimp only [f]; rw [Real.depressedCubic_def, hp_eq]; linarith
  have hp2r : 0 < f (2 * r) := by dsimp only [f]; rw [Real.depressedCubic_def, hp_eq]; linarith
  obtain ⟨t₁, ht₁_mem, ht₁⟩ := intermediate_value_Icc (by linarith : -2 * r ≤ -r)
    hf_cont.continuousOn ⟨hm2r.le, hmr.le⟩
  obtain ⟨t₂, ht₂_mem, ht₂⟩ := intermediate_value_Icc' (by linarith : -r ≤ r)
    hf_cont.continuousOn ⟨hpr.le, hmr.le⟩
  obtain ⟨t₃, ht₃_mem, ht₃⟩ := intermediate_value_Icc (by linarith : r ≤ 2 * r)
    hf_cont.continuousOn ⟨hpr.le, hp2r.le⟩
  have ht₁_lt : t₁ < -r := lt_of_le_of_ne ht₁_mem.2 fun h ↦ hmr.ne (h ▸ ht₁.symm)
  have ht₂_gt : -r < t₂ := lt_of_le_of_ne ht₂_mem.1 fun h ↦ hmr.ne (h ▸ ht₂.symm)
  have ht₂_lt : t₂ < r := lt_of_le_of_ne ht₂_mem.2 fun h ↦ hpr.ne (h ▸ ht₂)
  have ht₃_gt : r < t₃ := lt_of_le_of_ne ht₃_mem.1 fun h ↦ hpr.ne (h ▸ ht₃)
  refine ⟨t₁, t₂, t₃, ht₁_lt.trans ht₂_gt, ht₂_lt.trans ht₃_gt, ?_⟩
  let g : ℂ[X] := Polynomial.X ^ 3 + Polynomial.C (p : ℂ) * Polynomial.X + Polynomial.C (q : ℂ)
  let h : ℂ[X] := (Polynomial.X - Polynomial.C (t₁ : ℂ)) *
    (Polynomial.X - Polynomial.C (t₂ : ℂ)) * (Polynomial.X - Polynomial.C (t₃ : ℂ))
  have hgh_zero : g - h = 0 := by
    by_contra hne
    have hgh_form : g - h = Polynomial.C ((t₁ : ℂ) + t₂ + t₃) * Polynomial.X ^ 2 +
        Polynomial.C ((p : ℂ) - ((t₁ : ℂ) * t₂ + t₁ * t₃ + t₂ * t₃)) * Polynomial.X +
        Polynomial.C ((q : ℂ) + (t₁ : ℂ) * t₂ * t₃) := by
      dsimp only [g, h]; simp only [map_add, map_mul, map_sub]; ring
    have hdeg_le : (g - h).natDegree ≤ 2 := by rw [hgh_form]; compute_degree!
    have hroots : ({(t₁ : ℂ), (t₂ : ℂ), (t₃ : ℂ)} : Finset ℂ) ⊆ (g - h).roots.toFinset := by
      intro w hw
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot, Polynomial.eval_sub,
        sub_eq_zero]
      rcases Finset.mem_insert.mp hw with rfl | hw
      · simp only [g, h, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, sub_self, zero_mul]
        exact_mod_cast (by simpa [f, Real.depressedCubic_def] using ht₁)
      · rcases Finset.mem_insert.mp hw with rfl | hw
        · simp only [g, h, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, sub_self, mul_zero,
            zero_mul]
          exact_mod_cast (by simpa [f, Real.depressedCubic_def] using ht₂)
        · rw [Finset.mem_singleton] at hw; subst hw
          simp only [g, h, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, sub_self, mul_zero]
          exact_mod_cast (by simpa [f, Real.depressedCubic_def] using ht₃)
    have hcard : 3 ≤ (g - h).natDegree := by
      have hc3 : ({(t₁ : ℂ), (t₂ : ℂ), (t₃ : ℂ)} : Finset ℂ).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [(ht₂_lt.trans ht₃_gt).ne]
        · simp [(ht₁_lt.trans ht₂_gt).ne, ((ht₁_lt.trans ht₂_gt).trans (ht₂_lt.trans ht₃_gt)).ne]
      exact hc3 ▸ (Finset.card_le_card hroots).trans
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (g - h)))
    omega
  intro s
  have hev := congrArg (Polynomial.eval s) (sub_eq_zero.mp hgh_zero)
  simpa [g, h] using hev

private lemma tendsto_cubic_real_section_err {μ : ProbabilityMeasure ℝ} {q₁ q₂ : ℝ}
    (hcubic : ∀ z : ℂ, z ∉ ((↑) : ℝ → ℂ) '' Set.Icc (0 : ℝ) 4 →
      let S := -resolventTransform (μ : Measure ℝ) z
      z ^ 2 * S ^ 3 - z ^ 2 * S ^ 2 + (q₁ : ℂ) * z * S + (q₂ : ℂ) = 0)
    {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun η : ℝ ↦
      let z : ℂ := (x : ℂ) + η * I
      let S : ℂ := -resolventTransform (μ : Measure ℝ) z
      ‖S ^ 3 - S ^ 2 + ((q₁ / x : ℝ) : ℂ) * S + ((q₂ / x ^ 2 : ℝ) : ℂ)‖) (𝓝[>] 0) (𝓝 0) := by
  let M : ℝ := 1 + |q₁| / |x| + |q₂| / x ^ 2
  have hle : ∀ᶠ η : ℝ in 𝓝[>] 0,
      let z : ℂ := (x : ℂ) + η * I
      let S : ℂ := -resolventTransform (μ : Measure ℝ) z
      ‖S ^ 3 - S ^ 2 + ((q₁ / x : ℝ) : ℂ) * S + ((q₂ / x ^ 2 : ℝ) : ℂ)‖ ≤
        ‖((q₁ : ℂ) / (x : ℂ) - (q₁ : ℂ) / z)‖ * M +
          ‖((q₂ : ℂ) / (x : ℂ) ^ 2 - (q₂ : ℂ) / z ^ 2)‖ := by
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    set z : ℂ := (x : ℂ) + η * I
    set S : ℂ := -resolventTransform (μ : Measure ℝ) z
    have hS_norm : ‖S‖ ≤ M := by
      simpa [S, z, M] using norm_resolventTransform_le_of_cubic hcubic hx hη
    have hz_not : z ∉ ((↑) : ℝ → ℂ) '' Set.Icc (0 : ℝ) 4 :=
      Complex.notMem_image_ofReal_of_im_ne_zero (by simpa [z] using hη.ne')
    have hz0 : z ≠ 0 := fun h ↦ hx (by simpa [z] using congrArg Complex.re h)
    have hcub := hcubic z hz_not
    change z ^ 2 * S ^ 3 - z ^ 2 * S ^ 2 + (q₁ : ℂ) * z * S + (q₂ : ℂ) = 0 at hcub
    have hdiv : S ^ 3 - S ^ 2 + ((q₁ : ℂ) / z) * S + (q₂ : ℂ) / z ^ 2 = 0 := by
      field_simp [hz0]; linear_combination hcub
    have hdiff : S ^ 3 - S ^ 2 + ((q₁ / x : ℝ) : ℂ) * S + ((q₂ / x ^ 2 : ℝ) : ℂ) =
        ((q₁ : ℂ) / (x : ℂ) - (q₁ : ℂ) / z) * S +
          ((q₂ : ℂ) / (x : ℂ) ^ 2 - (q₂ : ℂ) / z ^ 2) := by
      rw [Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_pow]
      linear_combination hdiv
    dsimp only
    rw [hdiff]
    exact (norm_add_le _ _).trans (add_le_add
      (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left hS_norm (norm_nonneg _)) le_rfl)
  have hz_tend : Tendsto (fun η : ℝ ↦ (x : ℂ) + η * I) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
    have hcont : Continuous fun η : ℝ ↦ (x : ℂ) + (η : ℂ) * I := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hr1 : Tendsto (fun η : ℝ ↦ ‖(q₁ : ℂ) / (x : ℂ) - (q₁ : ℂ) / ((x : ℂ) + η * I)‖ * M)
      (𝓝[>] 0) (𝓝 0) := by
    have hdiv : Tendsto (fun η : ℝ ↦ (q₁ : ℂ) / (x : ℂ) - (q₁ : ℂ) / ((x : ℂ) + η * I))
        (𝓝[>] 0) (𝓝 0) := by
      simpa [sub_self] using (tendsto_const_nhds (x := (q₁ : ℂ) / (x : ℂ))).sub
        ((tendsto_const_nhds (x := (q₁ : ℂ))).div hz_tend hxc)
    simpa using hdiv.norm.mul_const M
  have hr2 : Tendsto (fun η : ℝ ↦ ‖(q₂ : ℂ) / (x : ℂ) ^ 2 -
      (q₂ : ℂ) / ((x : ℂ) + η * I) ^ 2‖) (𝓝[>] 0) (𝓝 0) := by
    have hdiv : Tendsto (fun η : ℝ ↦ (q₂ : ℂ) / (x : ℂ) ^ 2 -
        (q₂ : ℂ) / ((x : ℂ) + η * I) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hlim := (tendsto_const_nhds (x := (q₂ : ℂ) / (x : ℂ) ^ 2)).sub
        ((tendsto_const_nhds (x := (q₂ : ℂ))).div (hz_tend.pow 2) (pow_ne_zero 2 hxc))
      rw [sub_self] at hlim
      exact hlim
    simpa using hdiv.norm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using hr1.add hr2)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hle

private lemma tendsto_im_resolventTransform_gt_upperEndpoint {μ : ProbabilityMeasure ℝ}
    {q₁ q₂ : ℝ} (hq₂ : 0 ≤ q₂) (hq : q₁ + q₂ = 1)
    (hcubic : ∀ z : ℂ, z ∉ ((↑) : ℝ → ℂ) '' Set.Icc (0 : ℝ) 4 →
      let S := -resolventTransform (μ : Measure ℝ) z
      z ^ 2 * S ^ 3 - z ^ 2 * S ^ 2 + (q₁ : ℂ) * z * S + (q₂ : ℂ) = 0)
    {x : ℝ} (hx : azdUpperEndpoint q₁ q₂ < x) :
    Tendsto (fun η : ℝ ↦ (resolventTransform (μ : Measure ℝ) ((x : ℂ) + η * I)).im)
      (𝓝[>] 0) (𝓝 0) := by
  have hx_pos : 0 < x := (azdUpperEndpoint_pos hq₂ hq).trans hx
  have hQ_neg : azdQuad q₁ q₂ x < 0 := by
    rw [azdQuad_eq_factor hq (by linarith) x]
    have hlow := azdLowerRoot_le_zero hq₂ hq
    exact mul_neg_of_pos_of_neg (mul_pos (by positivity) (by linarith)) (sub_neg.mpr hx)
  set p : ℝ := q₁ / x - 1 / 3
  set q : ℝ := q₂ / x ^ 2 + q₁ / (3 * x) - 2 / 27
  have hrad_neg : Real.depressedCubicRadicand p q < 0 := by
    rw [depressedCubicRadicand_eq_azdQuad hq hx_pos.ne']
    exact div_neg_of_neg_of_pos hQ_neg (by positivity)
  obtain ⟨t₁, t₂, t₃, -, -, hfac⟩ := depressedCubic_neg_discriminant_three_roots hrad_neg
  have hbound : ∀ η : ℝ,
      let z : ℂ := (x : ℂ) + η * I
      let S : ℂ := -resolventTransform (μ : Measure ℝ) z
      ‖(resolventTransform (μ : Measure ℝ) z).im‖ ^ 3 ≤
        ‖S ^ 3 - S ^ 2 + ((q₁ / x : ℝ) : ℂ) * S + ((q₂ / x ^ 2 : ℝ) : ℂ)‖ := by
    intro η z S
    have h1 := hfac (S - 1 / 3)
    rw [depressedCubic_shift_idC q₁ q₂ x hx_pos.ne' S] at h1
    have him_le : ∀ r : ℝ, |S.im| ≤ ‖S - (r : ℂ)‖ := fun r ↦ by
      have hre : (S - (r : ℂ)).im = S.im := by simp
      rw [← hre]; exact Complex.abs_im_le_norm _
    calc ‖(resolventTransform (μ : Measure ℝ) z).im‖ ^ 3 = |S.im| * |S.im| * |S.im| := by
          rw [Real.norm_eq_abs]; dsimp only [S]; rw [Complex.neg_im, abs_neg]; ring
      _ ≤ ‖S - (t₁ + 1 / 3 : ℝ)‖ * ‖S - (t₂ + 1 / 3 : ℝ)‖ * ‖S - (t₃ + 1 / 3 : ℝ)‖ := by
          gcongr <;> exact him_le _
      _ = ‖(S - 1 / 3 - t₁) * (S - 1 / 3 - t₂) * (S - 1 / 3 - t₃)‖ := by
          push_cast; simp only [norm_mul]; congr 1 <;> ring_nf
      _ = ‖S ^ 3 - S ^ 2 + ((q₁ / x : ℝ) : ℂ) * S + ((q₂ / x ^ 2 : ℝ) : ℂ)‖ := by rw [← h1]
  have hcube0 : Tendsto (fun η : ℝ ↦ ‖(resolventTransform (μ : Measure ℝ)
      ((x : ℂ) + η * I)).im‖ ^ 3) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_cubic_real_section_err hcubic hx_pos.ne')
      (Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) 3)
      (Eventually.of_forall hbound)
  have hnorm0 : Tendsto (fun η : ℝ ↦ ‖(resolventTransform (μ : Measure ℝ)
      ((x : ℂ) + η * I)).im‖) (𝓝[>] 0) (𝓝 0) := by
    have hrpow : Tendsto (fun η : ℝ ↦ (‖(resolventTransform (μ : Measure ℝ)
        ((x : ℂ) + η * I)).im‖ ^ 3) ^ ((1 : ℝ) / 3)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow (by norm_num : ((1 : ℝ) / 3) ≠ 0)] using
        (Real.continuous_rpow_const
          (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)).continuousAt.tendsto.comp hcube0
    refine hrpow.congr fun η ↦ ?_
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0

private lemma cubic_factor_complex (U V : ℝ) (s : ℂ) :
    let t₀ : ℝ := U + V
    let βim : ℝ := √3 / 2 * (U - V)
    s ^ 3 - 3 * ((U : ℂ) * (V : ℂ)) * s - ((U : ℂ) ^ 3 + (V : ℂ) ^ 3) =
      (s - (t₀ : ℂ)) * (s + (t₀ : ℂ) / 2 - (βim : ℂ) * I) *
        (s + (t₀ : ℂ) / 2 + (βim : ℂ) * I) := by
  intro t₀ βim
  have hsq3 : (√(3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
  have hβ2 : (βim : ℂ) ^ 2 = ((3 / 4 : ℝ) : ℂ) * ((U : ℂ) - (V : ℂ)) ^ 2 := by
    dsimp only [βim]; push_cast
    linear_combination ((U : ℂ) - (V : ℂ)) ^ 2 / 4 * hsq3
  have hquad : (s + (t₀ : ℂ) / 2 - (βim : ℂ) * I) * (s + (t₀ : ℂ) / 2 + (βim : ℂ) * I) =
      (s + ((U : ℂ) + (V : ℂ)) / 2) ^ 2 + ((3 / 4 : ℝ) : ℂ) * ((U : ℂ) - (V : ℂ)) ^ 2 := by
    calc (s + (t₀ : ℂ) / 2 - (βim : ℂ) * I) * (s + (t₀ : ℂ) / 2 + (βim : ℂ) * I)
        = (s + (t₀ : ℂ) / 2) ^ 2 - (βim : ℂ) ^ 2 * (I : ℂ) ^ 2 := by ring
      _ = (s + (t₀ : ℂ) / 2) ^ 2 + (βim : ℂ) ^ 2 := by rw [hI2]; ring
      _ = _ := by dsimp only [t₀]; rw [hβ2]; push_cast; ring
  conv_rhs => rw [mul_assoc, hquad]
  dsimp only [t₀]
  push_cast
  ring

private lemma cardano_cubic_factor_Ioo {q₁ q₂ x : ℝ} (hq₂ : 0 ≤ q₂) (hq : q₁ + q₂ = 1)
    (hx : x ∈ Set.Ioo 0 (azdUpperEndpoint q₁ q₂)) :
    ∃ s₀ αre βim : ℝ,
      0 < βim ∧ (0 < q₂ → s₀ < 0) ∧
      βim = Real.pi * azdDensity q₁ q₂ x ∧
      ∀ s : ℂ, s ^ 3 - s ^ 2 + ((q₁ / x : ℝ) : ℂ) * s + ((q₂ / x ^ 2 : ℝ) : ℂ) =
        (s - (s₀ : ℂ)) * (s - ((αre : ℂ) + (βim : ℂ) * I)) *
          (s - ((αre : ℂ) - (βim : ℂ) * I)) := by
  set p : ℝ := q₁ / x - 1 / 3
  set q : ℝ := q₂ / x ^ 2 + q₁ / (3 * x) - 2 / 27
  set t₀ : ℝ := Real.cardanoRoot p q
  set s₀ : ℝ := 1 / 3 + t₀
  set αre : ℝ := 1 / 3 - t₀ / 2
  set βim : ℝ := Real.pi * azdDensity q₁ q₂ x
  have hx0 : 0 < x := hx.1
  have hQ : 0 < azdQuad q₁ q₂ x := azdQuad_pos_of_mem_Ioo hq₂ hq hx
  have hβ_pos : 0 < βim := mul_pos Real.pi_pos (azdDensity_pos hq₂ hq hx)
  have hrad_pos : 0 < Real.depressedCubicRadicand p q := by
    rw [depressedCubicRadicand_eq_azdQuad hq hx0.ne']; exact div_pos hQ (by positivity)
  have hdisc_neg : Real.depressedCubicDiscriminant p q < 0 := by
    rw [Real.depressedCubicRadicand_eq_neg_discriminant_div] at hrad_pos; linarith
  have hs₀_neg : 0 < q₂ → s₀ < 0 := by
    intro hq₂_pos
    have hf_pos : 0 < Real.depressedCubic p q (-(1 : ℝ) / 3) := by
      have h0 := depressedCubic_shift_id q₁ q₂ x 0 hx0.ne'
      rw [show (0 : ℝ) - 1 / 3 = -(1 : ℝ) / 3 by ring, zero_pow two_ne_zero,
        show (0 : ℝ) ^ 3 = 0 by norm_num, sub_zero, mul_zero, zero_add, zero_add] at h0
      rw [h0]; exact div_pos hq₂_pos (sq_pos_of_pos hx0)
    by_contra hge; push Not at hge
    have ht0_ge : -(1 : ℝ) / 3 ≤ t₀ := by dsimp only [s₀] at hge; linarith
    set M : ℝ := 1 + |p| + |q|
    have hm_neg : Real.depressedCubic p q (-M) < 0 := by
      rw [Real.depressedCubic_def]
      have hM_ge : |p| + |q| + 1 ≤ M := by dsimp only [M]; linarith
      have hM1 : 1 ≤ M := by dsimp only [M]; linarith [abs_nonneg p, abs_nonneg q]
      have hpm : p * (-M) ≤ |p| * M := by
        calc p * (-M) = (-p) * M := by ring
          _ ≤ |(-p)| * M := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
          _ = |p| * M := by rw [abs_neg]
      have hq_le : q ≤ |q| * M := (le_abs_self q).trans (le_mul_of_one_le_right (abs_nonneg q) hM1)
      have hM_lt : |p| * M + |q| * M < M ^ 3 := by
        have h1 : (|p| + |q|) * M < M * M := by nlinarith
        have h2 : M * M ≤ M ^ 3 := by nlinarith
        linarith
      linarith
    have hcont : Continuous (Real.depressedCubic p q) := by
      have hf : Real.depressedCubic p q = fun t ↦ t ^ 3 + p * t + q :=
        funext (Real.depressedCubic_def p q)
      rw [hf]; fun_prop
    obtain ⟨t', ht'_mem, ht'_eq⟩ := intermediate_value_Icc
      (by dsimp only [M]; linarith [abs_nonneg p, abs_nonneg q] : -M ≤ -(1 : ℝ) / 3)
      hcont.continuousOn ⟨hm_neg.le, hf_pos.le⟩
    have ht'_eq0 : t' = t₀ :=
      (Real.depressedCubic_eq_zero_iff_eq_cardanoRoot_of_discriminant_neg hdisc_neg t').mp ht'_eq
    have ht'_ne : t' ≠ -(1 : ℝ) / 3 := fun h ↦ hf_pos.ne' (h ▸ ht'_eq)
    exact ht'_ne (le_antisymm ht'_mem.2 (ht'_eq0 ▸ ht0_ge))
  set R : ℝ := √(Real.depressedCubicRadicand p q)
  set U : ℝ := Real.signedCbrt (-q / 2 + R)
  set V : ℝ := Real.signedCbrt (-q / 2 - R)
  have ht0_eq : t₀ = U + V := Real.cardanoRoot_def p q
  have hU3 : U ^ 3 = -q / 2 + R := Real.signedCbrt_pow_three _
  have hV3 : V ^ 3 = -q / 2 - R := Real.signedCbrt_pow_three _
  have hUV3 : (U * V) ^ 3 = (-p / 3) ^ 3 := by
    calc (U * V) ^ 3 = (-q / 2 + R) * (-q / 2 - R) := by rw [mul_pow, hU3, hV3]
      _ = q ^ 2 / 4 - Real.depressedCubicRadicand p q := by rw [← Real.sq_sqrt hrad_pos.le]; ring
      _ = (-p / 3) ^ 3 := by rw [Real.depressedCubicRadicand_def]; ring
  have hUV : U * V = -p / 3 := by rw [← Real.signedCbrt_cube (U * V), hUV3, Real.signedCbrt_cube]
  have hp_UV : p = -3 * (U * V) := by linarith
  have hq_UV : q = -(U ^ 3 + V ^ 3) := by linarith
  have hR_eq : R = 3 * √3 * √(azdQuad q₁ q₂ x) / (54 * x ^ 2) := by
    dsimp only [R]
    rw [depressedCubicRadicand_eq_azdQuad hq hx0.ne',
      show azdQuad q₁ q₂ x / (108 * x ^ 4) =
        (27 * azdQuad q₁ q₂ x) / (54 * x ^ 2) ^ 2 by ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity),
      Real.sqrt_mul (by norm_num),
      show √(27 : ℝ) = 3 * √3 by
        rw [show (27 : ℝ) = 3 ^ 2 * 3 by norm_num, Real.sqrt_mul (sq_nonneg 3),
          Real.sqrt_sq (by norm_num)]]
  have hq2_eq : -q / 2 = (2 * x ^ 2 - 9 * q₁ * x - 27 * q₂) / (54 * x ^ 2) := by
    dsimp only [q]; field_simp [hx0.ne']; ring
  have hscale_eq :
      Real.signedCbrt (54 * x ^ 2) = 3 * (2 : ℝ) ^ ((1 : ℝ) / 3) * x ^ ((2 : ℝ) / 3) := by
    have h54 : Real.signedCbrt (54 : ℝ) = 3 * (2 : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [show (54 : ℝ) = 3 ^ 3 * 2 by norm_num, Real.signedCbrt_mul, Real.signedCbrt_cube,
        Real.signedCbrt_of_nonneg (by norm_num)]
    have hx2 : Real.signedCbrt (x ^ 2) = x ^ ((2 : ℝ) / 3) := by
      rw [Real.signedCbrt_of_nonneg (sq_nonneg x), ← Real.rpow_natCast x 2, ← Real.rpow_mul hx0.le]
      ring_nf
    rw [Real.signedCbrt_mul, h54, hx2]
  have hU_eq : U = Real.signedCbrt (azdRadicandPlus q₁ q₂ x) /
      (3 * (2 : ℝ) ^ ((1 : ℝ) / 3) * x ^ ((2 : ℝ) / 3)) := by
    have harg : -q / 2 + R = azdRadicandPlus q₁ q₂ x / (54 * x ^ 2) := by
      rw [hq2_eq, hR_eq, azdRadicandPlus_def]; ring
    dsimp only [U]; rw [harg, Real.signedCbrt_div, hscale_eq]
  have hV_eq : V = Real.signedCbrt (azdRadicandMinus q₁ q₂ x) /
      (3 * (2 : ℝ) ^ ((1 : ℝ) / 3) * x ^ ((2 : ℝ) / 3)) := by
    have harg : -q / 2 - R = azdRadicandMinus q₁ q₂ x / (54 * x ^ 2) := by
      rw [hq2_eq, hR_eq, azdRadicandMinus_def]; ring
    dsimp only [V]; rw [harg, Real.signedCbrt_div, hscale_eq]
  have hβ_eq : βim = √3 / 2 * (U - V) := by
    have h24 : (2 : ℝ) ^ ((4 : ℝ) / 3) = 2 * (2 : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [show (4 : ℝ) / 3 = 1 + (1 : ℝ) / 3 by norm_num, Real.rpow_add (by norm_num),
        Real.rpow_one]
    have hsq3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h21_pos : (0 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
    have hx23_pos : 0 < x ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hx0 _
    have h3_pos : 0 < √(3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    dsimp only [βim]; rw [azdDensity_def, ite_eq_left hx, hU_eq, hV_eq, h24]
    field_simp [h21_pos.ne', hx23_pos.ne', h3_pos.ne', hpi_pos.ne']
    rw [hsq3]
  refine ⟨s₀, αre, βim, hβ_pos, hs₀_neg, rfl, fun s ↦ ?_⟩
  rw [← depressedCubic_shift_idC q₁ q₂ x hx0.ne' s]
  set t : ℂ := s - 1 / 3
  have hrel1 : s - (s₀ : ℂ) = t - ((U + V : ℝ) : ℂ) := by
    dsimp only [t, s₀]; rw [ht0_eq]; push_cast; ring
  have hrel2 : s - ((αre : ℂ) + (βim : ℂ) * I) =
      t + ((U + V : ℝ) : ℂ) / 2 - ((√3 / 2 * (U - V) : ℝ) : ℂ) * I := by
    dsimp only [t, αre]; rw [ht0_eq, hβ_eq]; push_cast; ring
  have hrel3 : s - ((αre : ℂ) - (βim : ℂ) * I) =
      t + ((U + V : ℝ) : ℂ) / 2 + ((√3 / 2 * (U - V) : ℝ) : ℂ) * I := by
    dsimp only [t, αre]; rw [ht0_eq, hβ_eq]; push_cast; ring
  rw [hrel1, hrel2, hrel3]
  calc t ^ 3 + (p : ℂ) * t + (q : ℂ)
      = t ^ 3 - 3 * ((U : ℂ) * (V : ℂ)) * t - ((U : ℂ) ^ 3 + (V : ℂ) ^ 3) := by
          rw [hp_UV, hq_UV]; push_cast; ring
    _ = _ := cubic_factor_complex U V t

private lemma tendsto_im_resolventTransform_mem_Ioo {μ : ProbabilityMeasure ℝ}
    {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (hq₂ : 0 < q₂) (hq : q₁ + q₂ = 1)
    (hcubic : ∀ z : ℂ, z ∉ ((↑) : ℝ → ℂ) '' Set.Icc (0 : ℝ) 4 →
      let S := -resolventTransform (μ : Measure ℝ) z
      z ^ 2 * S ^ 3 - z ^ 2 * S ^ 2 + (q₁ : ℂ) * z * S + (q₂ : ℂ) = 0)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 (azdUpperEndpoint q₁ q₂)) :
    Tendsto (fun η : ℝ ↦ (resolventTransform (μ : Measure ℝ) ((x : ℂ) + η * I)).im)
      (𝓝[>] 0) (𝓝 (Real.pi * azdDensity q₁ q₂ x)) := by
  obtain ⟨s₀, αre, βim, hβ_pos, hs₀_neg_fn, hβ_eq, hfac⟩ :=
    cardano_cubic_factor_Ioo hq₂.le hq hx
  have hx0 : 0 < x := hx.1
  have hs₀_neg : s₀ < 0 := hs₀_neg_fn hq₂
  set A : ℝ := x ^ 2 * (3 * s₀ ^ 2 - 2 * s₀) + q₁ * x
  set B : ℝ := (-s₀) * (2 * x * s₀ ^ 2 - 2 * x * s₀ + q₁)
  have hA_pos : 0 < A := by
    dsimp only [A]
    have h1 : 0 < 3 * s₀ ^ 2 - 2 * s₀ := by nlinarith [sq_pos_of_neg hs₀_neg]
    have h2 : 0 ≤ q₁ * x := mul_nonneg hq₁ hx0.le
    nlinarith [sq_pos_of_pos hx0]
  have hB_pos : 0 < B := by
    dsimp only [B]
    have hxs : x * s₀ < 0 := mul_neg_of_pos_of_neg hx0 hs₀_neg
    have h2 : 0 < 2 * x * s₀ ^ 2 - 2 * x * s₀ + q₁ := by
      have hsq : 0 < 2 * x * s₀ ^ 2 := mul_pos (mul_pos (by norm_num) hx0) (sq_pos_of_neg hs₀_neg)
      linarith
    exact mul_pos (neg_pos.mpr hs₀_neg) h2
  let R₁ : ℂ → ℂ → ℂ := fun h δ ↦
    (x : ℂ) ^ 2 * (δ ^ 2 + (3 * (s₀ : ℂ) - 1) * δ) +
      (2 * (x : ℂ) * h + h ^ 2) * (δ ^ 2 + (3 * (s₀ : ℂ) - 1) * δ +
        (3 * (s₀ : ℂ) ^ 2 - 2 * (s₀ : ℂ))) +
      (q₁ : ℂ) * h
  have hR₁_cont : Continuous (fun p : ℂ × ℂ ↦ R₁ p.1 p.2) := by dsimp only [R₁]; fun_prop
  have hR₁_tend : Tendsto (fun p : ℂ × ℂ ↦ R₁ p.1 p.2) (𝓝 (0, 0)) (𝓝 0) := by
    have h0 : R₁ (0 : ℂ) (0 : ℂ) = 0 := by simp [R₁]
    have ht := hR₁_cont.tendsto ((0 : ℂ), (0 : ℂ))
    dsimp only at ht
    rwa [h0] at ht
  set ε₀ : ℝ := min (A / 2) (A * B / (4 * (|s₀ ^ 3 - s₀ ^ 2| + 1)))
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (div_pos (mul_pos hA_pos hB_pos) (by positivity))
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_ball⟩ := Metric.tendsto_nhds_nhds.mp hR₁_tend ε₀ hε₀_pos
  set ρ : ℝ := min (1 / 2) (ρ₀ / 2)
  have hρ_pos : 0 < ρ := by positivity
  have hρ_le1 : ρ ≤ 1 := by linarith [min_le_left (1 / 2 : ℝ) (ρ₀ / 2)]
  have hsep : ∀ {η : ℝ}, 0 < η → η ≤ ρ →
      ρ ≤ ‖-resolventTransform (μ : Measure ℝ) ((x : ℂ) + η * I) - (s₀ : ℂ)‖ := by
    intro η hη hηρ
    by_contra hlt
    push Not at hlt
    set z : ℂ := (x : ℂ) + η * I
    set h : ℂ := (η : ℂ) * I
    set S : ℂ := -resolventTransform (μ : Measure ℝ) z
    set δ : ℂ := S - (s₀ : ℂ)
    have hη_lt : ‖h‖ < ρ₀ := by
      rw [show ‖h‖ = η by simp [h, abs_of_pos hη]]
      linarith [min_le_right (1 / 2 : ℝ) (ρ₀ / 2)]
    have hδ_lt : ‖δ‖ < ρ₀ := hlt.trans_le (by linarith [min_le_right (1 / 2 : ℝ) (ρ₀ / 2)])
    have hR_lt : ‖R₁ h δ‖ < ε₀ := by
      have hp : dist (h, δ) (0, 0) < ρ₀ := by
        simpa [Prod.dist_eq, dist_zero_right] using max_lt hη_lt hδ_lt
      simpa [dist_zero_right] using hρ₀_ball hp
    have hcub := hcubic z (Complex.notMem_image_ofReal_of_im_ne_zero (by simpa [z] using hη.ne'))
    change z ^ 2 * S ^ 3 - z ^ 2 * S ^ 2 + (q₁ : ℂ) * z * S + (q₂ : ℂ) = 0 at hcub
    have hs₀_root : (x : ℂ) ^ 2 * (s₀ : ℂ) ^ 3 - (x : ℂ) ^ 2 * (s₀ : ℂ) ^ 2 +
        (q₁ : ℂ) * (x : ℂ) * (s₀ : ℂ) + (q₂ : ℂ) = 0 := by
      have h0 : (s₀ : ℂ) ^ 3 - (s₀ : ℂ) ^ 2 + ((q₁ / x : ℝ) : ℂ) * (s₀ : ℂ) +
          ((q₂ / x ^ 2 : ℝ) : ℂ) = 0 := by rw [hfac (s₀ : ℂ), sub_self, zero_mul, zero_mul]
      have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
      push_cast at h0; field_simp [hxc] at h0; linear_combination h0
    have hid : δ * ((A : ℂ) + R₁ h δ) = (B : ℂ) * h - ((s₀ : ℂ) ^ 3 - (s₀ : ℂ) ^ 2) * h ^ 2 := by
      have hsub := hcub
      rw [show z = (x : ℂ) + h from rfl, show S = (s₀ : ℂ) + δ by ring] at hsub
      dsimp only [A, B, R₁]; push_cast; linear_combination hsub - hs₀_root
    set Z : ℂ := (A : ℂ) + R₁ h δ
    set W : ℂ := (B : ℂ) * h - ((s₀ : ℂ) ^ 3 - (s₀ : ℂ) ^ 2) * h ^ 2
    have hZre_ge : A / 2 ≤ Z.re := by
      have hre2 : |(R₁ h δ).re| ≤ ‖R₁ h δ‖ := Complex.abs_re_le_norm _
      have hR_leA : ‖R₁ h δ‖ ≤ A / 2 := hR_lt.le.trans (min_le_left _ _)
      have h1 : Z.re = A + (R₁ h δ).re := by simp [Z]
      linarith [(abs_le.mp (hre2.trans hR_leA)).1]
    have hZ0 : Z ≠ 0 := fun h0 ↦ (by linarith : 0 < Z.re).ne' (by simp [h0])
    have hδ_eq : δ = W / Z := eq_div_of_mul_eq hZ0 hid
    have hW_eq : W = (((s₀ ^ 3 - s₀ ^ 2) * η ^ 2 : ℝ) : ℂ) + ((B * η : ℝ) : ℂ) * I := by
      dsimp only [W, h]; have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq; push_cast
      linear_combination -(((s₀ : ℂ) ^ 3 - (s₀ : ℂ) ^ 2) * (η : ℂ) ^ 2) * hI2
    have hWre : W.re = (s₀ ^ 3 - s₀ ^ 2) * η ^ 2 := by
      rw [hW_eq]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im]
      ring
    have hWim : W.im = B * η := by
      rw [hW_eq]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
    have hZim_le : |Z.im| ≤ A * B / (4 * (|s₀ ^ 3 - s₀ ^ 2| + 1)) := by
      have h1 : Z.im = (R₁ h δ).im := by simp [Z]
      rw [h1]; exact ((Complex.abs_im_le_norm _).trans hR_lt.le).trans (min_le_right _ _)
    have hnum_pos : 0 < W.im * Z.re - W.re * Z.im := by
      have h1 : A * B / 2 * η ≤ W.im * Z.re := by
        rw [hWim]
        calc A * B / 2 * η = (B * η) * (A / 2) := by ring
          _ ≤ (B * η) * Z.re := mul_le_mul_of_nonneg_left hZre_ge (mul_pos hB_pos hη).le
      have h2 : W.re * Z.im ≤ A * B / 4 * η := by
        have hden0 : |s₀ ^ 3 - s₀ ^ 2| + 1 ≠ 0 := by positivity
        calc W.re * Z.im ≤ |W.re * Z.im| := le_abs_self _
          _ = |s₀ ^ 3 - s₀ ^ 2| * η ^ 2 * |Z.im| := by rw [abs_mul, hWre, abs_mul, abs_sq]
          _ ≤ |s₀ ^ 3 - s₀ ^ 2| * (1 * η) * (A * B / (4 * (|s₀ ^ 3 - s₀ ^ 2| + 1))) := by
              have hη1 : η ≤ 1 := hηρ.trans hρ_le1
              have hηsq : η ^ 2 ≤ 1 * η := by nlinarith
              gcongr
          _ = A * B / 4 * η * (|s₀ ^ 3 - s₀ ^ 2| / (|s₀ ^ 3 - s₀ ^ 2| + 1)) := by
              field_simp [hden0]
          _ ≤ A * B / 4 * η * 1 := by
              gcongr; exact (div_le_one (by positivity)).mpr (by linarith)
          _ = A * B / 4 * η := by ring
      linarith [mul_pos (mul_pos hA_pos hB_pos) hη]
    have hδim_pos : 0 < δ.im := by
      rw [hδ_eq, Complex.div_im, ← sub_div]; exact div_pos hnum_pos (Complex.normSq_pos.mpr hZ0)
    have hSim_neg : S.im < 0 := by
      have him := im_resolventTransform_pos (μ := (μ : Measure ℝ)) (z := z)
        (IsProbabilityMeasure.ne_zero _) (by simpa [z] using hη)
      dsimp only [S]; rw [Complex.neg_im]; linarith
    have hδim_eq : δ.im = S.im := by dsimp only [δ]; simp
    linarith
  have hclose : ∀ᶠ η : ℝ in 𝓝[>] 0,
      ‖-resolventTransform (μ : Measure ℝ) ((x : ℂ) + η * I) - ((αre : ℂ) - (βim : ℂ) * I)‖ ≤
        (let z : ℂ := (x : ℂ) + η * I; let S : ℂ := -resolventTransform (μ : Measure ℝ) z
          ‖S ^ 3 - S ^ 2 + ((q₁ / x : ℝ) : ℂ) * S + ((q₂ / x ^ 2 : ℝ) : ℂ)‖) /
          (ρ * βim) := by
    filter_upwards [Ioo_mem_nhdsGT hρ_pos] with η ⟨hη, hηρ⟩
    set z : ℂ := (x : ℂ) + η * I
    set S : ℂ := -resolventTransform (μ : Measure ℝ) z
    have hsep1 : ρ ≤ ‖S - (s₀ : ℂ)‖ := hsep hη hηρ.le
    have hSim_neg : S.im < 0 := by
      have him := im_resolventTransform_pos (μ := (μ : Measure ℝ)) (z := z)
        (IsProbabilityMeasure.ne_zero _) (by simpa [z] using hη)
      dsimp only [S]; rw [Complex.neg_im]; linarith
    have hsep2 : βim ≤ ‖S - ((αre : ℂ) + (βim : ℂ) * I)‖ := by
      have him_eq : (S - ((αre : ℂ) + (βim : ℂ) * I)).im = S.im - βim := by simp
      have habs : βim ≤ |S.im - βim| := by rw [abs_of_neg (by linarith)]; linarith
      exact habs.trans (him_eq ▸ Complex.abs_im_le_norm _)
    rw [le_div_iff₀ (by positivity)]
    calc ‖S - ((αre : ℂ) - (βim : ℂ) * I)‖ * (ρ * βim)
        = ρ * βim * ‖S - ((αre : ℂ) - (βim : ℂ) * I)‖ := by ring
      _ ≤ ‖S - (s₀ : ℂ)‖ * ‖S - ((αre : ℂ) + (βim : ℂ) * I)‖ *
            ‖S - ((αre : ℂ) - (βim : ℂ) * I)‖ := by gcongr
      _ = ‖S ^ 3 - S ^ 2 + ((q₁ / x : ℝ) : ℂ) * S + ((q₂ / x ^ 2 : ℝ) : ℂ)‖ := by
          rw [← norm_mul, ← norm_mul, ← hfac S]
  have hS_tend : Tendsto (fun η : ℝ ↦ -resolventTransform (μ : Measure ℝ) ((x : ℂ) + η * I))
      (𝓝[>] 0) (𝓝 ((αre : ℂ) - (βim : ℂ) * I)) :=
    tendsto_sub_nhds_zero_iff.mp (tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using (tendsto_cubic_real_section_err hcubic hx0.ne').div_const (ρ * βim))
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hclose))
  have hneg := ((Complex.continuous_im.tendsto _).comp hS_tend).neg
  rw [← hβ_eq]
  simpa only [Function.comp_def, Complex.neg_im, neg_neg, Complex.sub_im, Complex.ofReal_im,
    Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero,
    zero_sub] using hneg

end StieltjesInversion

/-! ### 3. Uniqueness, Probability Measure, and Full-Sequence `II_AZD` -/

section MainTheorem

private lemma continuous_im_resolventTransform {μ : Measure ℝ} [IsFiniteMeasure μ]
    {η : ℝ} (hη : 0 < η) :
    Continuous (fun x : ℝ ↦ (resolventTransform μ ((x : ℂ) + η * I)).im) := by
  have hcont : Continuous (fun x : ℝ ↦ resolventTransform μ ((x : ℂ) + η * I)) :=
    continuousOn_univ.mp
      (MeasureTheory.analyticOn_resolventTransform.continuousOn.comp
        (by fun_prop : Continuous fun x : ℝ ↦ (x : ℂ) + η * I).continuousOn fun x _ ↦ by
          rw [Set.mem_compl_iff, Complex.coe_algebraMap]
          exact Complex.notMem_image_ofReal_of_im_ne_zero (by simpa using hη.ne'))
  exact Complex.continuous_im.comp hcont

private lemma continuousOn_azdDensity {q₁ q₂ : ℝ} :
    ContinuousOn (azdDensity q₁ q₂) (Set.Ioo 0 (azdUpperEndpoint q₁ q₂)) := by
  have hQcont : Continuous (azdQuad q₁ q₂) := by
    have hf : azdQuad q₁ q₂ = fun x ↦
        -(1 + q₂) ^ 2 * x ^ 2 + (4 * q₁ ^ 3 + 18 * q₁ * q₂) * x + 27 * q₂ ^ 2 :=
      funext (azdQuad_def q₁ q₂)
    rw [hf]; fun_prop
  have hPcont : Continuous (azdRadicandPlus q₁ q₂) := by
    have hf : azdRadicandPlus q₁ q₂ = fun x ↦
        2 * x ^ 2 - 9 * q₁ * x - 27 * q₂ + 3 * √3 * √(azdQuad q₁ q₂ x) :=
      funext (azdRadicandPlus_def q₁ q₂)
    rw [hf]
    exact (by fun_prop : Continuous fun x : ℝ ↦ 2 * x ^ 2 - 9 * q₁ * x - 27 * q₂).add
      (continuous_const.mul hQcont.sqrt)
  have hMcont : Continuous (azdRadicandMinus q₁ q₂) := by
    have hf : azdRadicandMinus q₁ q₂ = fun x ↦
        2 * x ^ 2 - 9 * q₁ * x - 27 * q₂ - 3 * √3 * √(azdQuad q₁ q₂ x) :=
      funext (azdRadicandMinus_def q₁ q₂)
    rw [hf]
    exact (by fun_prop : Continuous fun x : ℝ ↦ 2 * x ^ 2 - 9 * q₁ * x - 27 * q₂).sub
      (continuous_const.mul hQcont.sqrt)
  have hden_cont : ContinuousOn (fun x : ℝ ↦
      (2 : ℝ) ^ ((4 : ℝ) / 3) * √3 * Real.pi * x ^ ((2 : ℝ) / 3))
      (Set.Ioo 0 (azdUpperEndpoint q₁ q₂)) :=
    continuousOn_const.mul (continuousOn_id.rpow_const fun _ hx ↦ Or.inl hx.1.ne')
  have hquot : ContinuousOn (fun x : ℝ ↦
      (Real.signedCbrt (azdRadicandPlus q₁ q₂ x) - Real.signedCbrt (azdRadicandMinus q₁ q₂ x)) /
        ((2 : ℝ) ^ ((4 : ℝ) / 3) * √3 * Real.pi * x ^ ((2 : ℝ) / 3)))
      (Set.Ioo 0 (azdUpperEndpoint q₁ q₂)) := by
    refine ((Real.continuous_signedCbrt.comp hPcont).sub
      (Real.continuous_signedCbrt.comp hMcont)).continuousOn.div hden_cont fun x hx ↦ ?_
    have hx0 : 0 < x := hx.1
    have h2 : (0 : ℝ) < (2 : ℝ) ^ ((4 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
    have h3 : 0 < √(3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have hpi : 0 < Real.pi := Real.pi_pos
    have hxp : 0 < x ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hx0 _
    positivity
  exact hquot.congr fun x hx ↦ by rw [azdDensity_def, ite_eq_left hx]

private lemma tendsto_im_integral_of_pointwise {μ : ProbabilityMeasure ℝ} {q₁ q₂ : ℝ}
    (hcubic : ∀ z : ℂ, z ∉ ((↑) : ℝ → ℂ) '' Set.Icc (0 : ℝ) 4 →
      let S := -resolventTransform (μ : Measure ℝ) z
      z ^ 2 * S ^ 3 - z ^ 2 * S ^ 2 + (q₁ : ℂ) * z * S + (q₂ : ℂ) = 0)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) {g : ℝ → ℝ}
    (hpt : ∀ x ∈ Set.Ioc a b,
      Tendsto (fun η : ℝ ↦ (resolventTransform (μ : Measure ℝ) ((x : ℂ) + η * I)).im)
        (𝓝[>] 0) (𝓝 (g x))) :
    Tendsto (fun η : ℝ ↦ Real.pi⁻¹ * ∫ x in a..b,
        (resolventTransform (μ : Measure ℝ) ((x : ℂ) + η * I)).im) (𝓝[>] 0)
      (𝓝 (Real.pi⁻¹ * ∫ x in Set.Ioc a b, g x)) := by
  let M : ℝ := 1 + |q₁| / |a| + |q₂| / a ^ 2
  have hdom : Tendsto (fun η : ℝ ↦ ∫ x in Set.Ioc a b,
      (resolventTransform (μ : Measure ℝ) ((x : ℂ) + η * I)).im) (𝓝[>] 0)
      (𝓝 (∫ x in Set.Ioc a b, g x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M) ?_ ?_
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
    · filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
      exact (continuous_im_resolventTransform hη).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
      have hx_pos : 0 < x := ha.trans hx.1
      have hnb := norm_resolventTransform_le_of_cubic hcubic hx_pos.ne' hη
      have him := Complex.abs_im_le_norm (resolventTransform (μ : Measure ℝ) ((x : ℂ) + η * I))
      have hle_M : 1 + |q₁| / |x| + |q₂| / x ^ 2 ≤ M := by
        dsimp only [M]; rw [abs_of_pos ha, abs_of_pos hx_pos]
        have h1 : |q₁| / x ≤ |q₁| / a := div_le_div_of_nonneg_left (abs_nonneg q₁) ha hx.1.le
        have h2 : |q₂| / x ^ 2 ≤ |q₂| / a ^ 2 :=
          div_le_div_of_nonneg_left (abs_nonneg q₂) (sq_pos_of_pos ha)
            (pow_le_pow_left₀ ha.le hx.1.le 2)
        linarith
      exact (Real.norm_eq_abs _ ▸ him).trans (hnb.trans hle_M)
    · exact ae_restrict_of_forall_mem measurableSet_Ioc hpt
  refine (hdom.const_mul Real.pi⁻¹).congr fun η ↦ ?_
  rw [intervalIntegral.intervalIntegral_eq_integral_uIoc, ite_eq_left hab.le, one_smul,
    Set.uIoc_of_le hab.le]

private lemma azdMeasure_eq_of_cubic {μ : ProbabilityMeasure ℝ} {q₁ q₂ : ℝ}
    (hq₁ : 0 ≤ q₁) (hq₂ : 0 < q₂) (hq : q₁ + q₂ = 1)
    (hsupp : (μ : Measure ℝ) (Set.Icc (0 : ℝ) 4)ᶜ = 0)
    (hcubic : ∀ z : ℂ, z ∉ ((↑) : ℝ → ℂ) '' Set.Icc (0 : ℝ) 4 →
      let S := -resolventTransform (μ : Measure ℝ) z
      z ^ 2 * S ^ 3 - z ^ 2 * S ^ 2 + (q₁ : ℂ) * z * S + (q₂ : ℂ) = 0) :
    (μ : Measure ℝ) = azdMeasure q₁ q₂ ∧ IsProbabilityMeasure (azdMeasure q₁ q₂) := by
  set c : ℝ := azdUpperEndpoint q₁ q₂
  have hc_pos : 0 < c := azdUpperEndpoint_pos hq₂.le hq
  have hsingle : ∀ x : ℝ, (μ : Measure ℝ) {x} = 0 := measure_singleton_eq_zero_of_cubic hcubic
  have hIoo_zero : ∀ {a b : ℝ}, c < a → a < b → (μ : Measure ℝ) (Set.Ioo a b) = 0 := by
    intro a b hca hab
    have hdom := tendsto_im_integral_of_pointwise hcubic (hc_pos.trans hca) hab (g := fun _ ↦ 0)
      fun x hx ↦ tendsto_im_resolventTransform_gt_upperEndpoint hq₂.le hq hcubic (hca.trans hx.1)
    simp only [integral_zero, mul_zero] at hdom
    have hsp := tendsto_intervalIntegral_im_resolventTransform (μ := (μ : Measure ℝ)) hab
    have hzero_real : (μ : Measure ℝ).real (Set.Ioo a b) = 0 := by
      have huniq := tendsto_nhds_unique hsp hdom
      have ha0 : (μ : Measure ℝ).real {a} = 0 := by simp [measureReal_def, hsingle a]
      have hb0 : (μ : Measure ℝ).real {b} = 0 := by simp [measureReal_def, hsingle b]
      linarith
    rw [measureReal_def] at hzero_real
    exact (ENNReal.toReal_eq_zero_iff _).mp hzero_real |>.resolve_right (measure_ne_top _ _)
  have hIoi_zero : (μ : Measure ℝ) (Set.Ioi c) = 0 := by
    have hsub : Set.Ioi c ⊆ (⋃ m : ℕ, Set.Ioo (c + 1 / ((m : ℝ) + 1)) 5) ∪
        (Set.Icc (0 : ℝ) 4)ᶜ := by
      intro x (hx : c < x)
      rcases le_or_gt x 4 with hx4 | hx4
      · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
        exact Or.inl (Set.mem_iUnion.mpr ⟨m, by linarith, by linarith⟩)
      · exact Or.inr fun hmem ↦ hx4.not_ge hmem.2
    refine measure_mono_null hsub (measure_union_null (measure_iUnion_null fun m ↦ ?_) hsupp)
    rcases lt_or_ge (c + 1 / ((m : ℝ) + 1)) 5 with hlt | hge
    · exact hIoo_zero (by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]) hlt
    · rw [Set.Ioo_eq_empty (not_lt.mpr hge), measure_empty]
  have hcompl_zero : (μ : Measure ℝ) (Set.Ioo 0 c)ᶜ = 0 := by
    have hsub : (Set.Ioo (0 : ℝ) c)ᶜ ⊆ (Set.Icc (0 : ℝ) 4)ᶜ ∪ {0} ∪ {c} ∪ Set.Ioi c := by
      intro x hx
      rw [Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt, not_lt] at hx
      rcases hx with hx0 | hxc
      · rcases eq_or_lt_of_le hx0 with rfl | hneg
        · exact Or.inl (Or.inl (Or.inr rfl))
        · exact Or.inl (Or.inl (Or.inl fun hmem ↦ hneg.not_ge hmem.1))
      · rcases eq_or_lt_of_le hxc with rfl | hgt
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr hgt
    exact measure_mono_null hsub
      (measure_union_null (measure_union_null (measure_union_null hsupp (hsingle 0)) (hsingle c))
        hIoi_zero)
  have hIoc_sub : ∀ {a b : ℝ}, 0 < a → a < b → b < c →
      (μ : Measure ℝ) (Set.Ioc a b) = azdMeasure q₁ q₂ (Set.Ioc a b) := by
    intro a b ha hab hbc
    have hIcc_sub : Set.Icc a b ⊆ Set.Ioo 0 c := fun x hx ↦
      ⟨ha.trans_le hx.1, hx.2.trans_lt hbc⟩
    have hint_dens : IntegrableOn (azdDensity q₁ q₂) (Set.Ioc a b) :=
      (continuousOn_azdDensity.mono hIcc_sub).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hdom := tendsto_im_integral_of_pointwise hcubic ha hab
      (g := fun x ↦ Real.pi * azdDensity q₁ q₂ x)
      fun x hx ↦ tendsto_im_resolventTransform_mem_Ioo hq₁ hq₂ hq hcubic
        ⟨ha.trans hx.1, hx.2.trans_lt hbc⟩
    have hpi_eq : Real.pi⁻¹ * ∫ x in Set.Ioc a b, Real.pi * azdDensity q₁ q₂ x =
        ∫ x in Set.Ioc a b, azdDensity q₁ q₂ x := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by field_simp [Real.pi_pos.ne']
    rw [hpi_eq] at hdom
    have hsp := tendsto_intervalIntegral_im_resolventTransform (μ := (μ : Measure ℝ)) hab
    have hreal_eq : (μ : Measure ℝ).real (Set.Ioc a b) =
        ∫ x in Set.Ioc a b, azdDensity q₁ q₂ x := by
      have huniq := tendsto_nhds_unique hsp hdom
      have ha0 : (μ : Measure ℝ).real {a} = 0 := by simp [measureReal_def, hsingle a]
      have hb0 : (μ : Measure ℝ).real {b} = 0 := by simp [measureReal_def, hsingle b]
      have hIoc_eq : (μ : Measure ℝ).real (Set.Ioc a b) = (μ : Measure ℝ).real (Set.Ioo a b) := by
        rw [← Set.Ioo_union_right hab, measureReal_union (by simp) (measurableSet_singleton b),
          hb0, add_zero]
      linarith
    have hazd : azdMeasure q₁ q₂ (Set.Ioc a b) =
        ENNReal.ofReal (∫ x in Set.Ioc a b, azdDensity q₁ q₂ x) := by
      rw [azdMeasure_def, withDensity_apply _ measurableSet_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal hint_dens
          (ae_of_all _ fun x ↦ azdDensity_nonneg hq₂.le hq x)]
    rw [hazd, ← hreal_eq, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hazd_compl : azdMeasure q₁ q₂ (Set.Ioo 0 c)ᶜ = 0 := by
    rw [azdMeasure_def, withDensity_apply _ measurableSet_Ioo.compl]
    have h0 : ∫⁻ x in (Set.Ioo 0 c)ᶜ, ENNReal.ofReal (azdDensity q₁ q₂ x) =
        ∫⁻ _ in (Set.Ioo 0 c)ᶜ, (0 : ℝ≥0∞) :=
      setLIntegral_congr_fun measurableSet_Ioo.compl fun x hx ↦ by
        rw [azdDensity_eq_zero_of_notMem hx, ENNReal.ofReal_zero]
    rw [h0]
    simp
  have hIoo_sub : ∀ {u v : ℝ}, 0 ≤ u → u < v → v ≤ c →
      (μ : Measure ℝ) (Set.Ioo u v) = azdMeasure q₁ q₂ (Set.Ioo u v) := by
    intro u v hu huv hvc
    let s : ℕ → Set ℝ := fun m ↦ Set.Ioc (u + (v - u) / ((m : ℝ) + 3)) (v - (v - u) / ((m : ℝ) + 3))
    have hs_mono : Monotone s := fun m n hmn x hx ↦ by
      have hmnr : (m : ℝ) + 3 ≤ (n : ℝ) + 3 := by exact_mod_cast Nat.add_le_add_right hmn 3
      have hdiv : (v - u) / ((n : ℝ) + 3) ≤ (v - u) / ((m : ℝ) + 3) :=
        div_le_div_of_nonneg_left (sub_pos.mpr huv).le (by positivity) hmnr
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hs_union : ⋃ m : ℕ, s m = Set.Ioo u v := by
      ext x; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioo, s]
      refine ⟨fun ⟨m, hm1, hm2⟩ ↦ ?_, fun ⟨hux, hxv⟩ ↦ ?_⟩
      · have hpos : 0 < (v - u) / ((m : ℝ) + 3) := div_pos (sub_pos.mpr huv) (by positivity)
        exact ⟨by linarith, by linarith⟩
      · have hδ : 0 < min (x - u) (v - x) := lt_min (sub_pos.mpr hux) (sub_pos.mpr hxv)
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (div_pos hδ (sub_pos.mpr huv))
        have hm' : (v - u) / ((m : ℝ) + 3) < min (x - u) (v - x) := by
          have h1 : (v - u) / ((m : ℝ) + 3) ≤ (v - u) / ((m : ℝ) + 1) :=
            div_le_div_of_nonneg_left (sub_pos.mpr huv).le (by positivity) (by linarith)
          have h2 : (v - u) / ((m : ℝ) + 1) < min (x - u) (v - x) := by
            calc (v - u) / ((m : ℝ) + 1) = (1 / ((m : ℝ) + 1)) * (v - u) := by ring
              _ < (min (x - u) (v - x) / (v - u)) * (v - u) := by gcongr
              _ = min (x - u) (v - x) := div_mul_cancel₀ _ (sub_pos.mpr huv).ne'
          exact h1.trans_lt h2
        exact ⟨m, by linarith [hm'.trans_le (min_le_left _ _)],
          by linarith [hm'.trans_le (min_le_right _ _)]⟩
    have hs_eq : ∀ m : ℕ, (μ : Measure ℝ) (s m) = azdMeasure q₁ q₂ (s m) := fun m ↦ by
      have hm3 : (2 : ℝ) < (m : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hpos : 0 < (v - u) / ((m : ℝ) + 3) := div_pos (sub_pos.mpr huv) (by positivity)
      have hhalf : 2 * ((v - u) / ((m : ℝ) + 3)) < v - u := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [sub_pos.mpr huv]
      exact hIoc_sub (by linarith) (by linarith) (by linarith)
    have ht1 : Tendsto (fun m ↦ (μ : Measure ℝ) (s m)) atTop (𝓝 ((μ : Measure ℝ) (Set.Ioo u v))) :=
      hs_union ▸ tendsto_measure_iUnion_atTop hs_mono
    have ht2 : Tendsto (fun m ↦ azdMeasure q₁ q₂ (s m)) atTop
        (𝓝 (azdMeasure q₁ q₂ (Set.Ioo u v))) :=
      hs_union ▸ tendsto_measure_iUnion_atTop hs_mono
    exact tendsto_nhds_unique (ht1.congr fun m ↦ hs_eq m) ht2
  have huniv : (μ : Measure ℝ) Set.univ = azdMeasure q₁ q₂ Set.univ := by
    calc (μ : Measure ℝ) Set.univ
        = (μ : Measure ℝ) (Set.Ioo 0 c) + (μ : Measure ℝ) (Set.Ioo 0 c)ᶜ :=
          (measure_add_measure_compl measurableSet_Ioo).symm
      _ = azdMeasure q₁ q₂ (Set.Ioo 0 c) + azdMeasure q₁ q₂ (Set.Ioo 0 c)ᶜ := by
          rw [hIoo_sub le_rfl hc_pos le_rfl, hcompl_zero, hazd_compl]
      _ = azdMeasure q₁ q₂ Set.univ := measure_add_measure_compl measurableSet_Ioo
  have hprob : IsProbabilityMeasure (azdMeasure q₁ q₂) := ⟨by rw [← huniv, measure_univ]⟩
  have hIoc_all : ∀ ⦃a b : ℝ⦄, a < b →
      (μ : Measure ℝ) (Set.Ioc a b) = azdMeasure q₁ q₂ (Set.Ioc a b) := by
    intro a b _
    have hmeas : MeasurableSet (Set.Ioo (0 : ℝ) c) := measurableSet_Ioo
    have hμ_int : (μ : Measure ℝ) (Set.Ioc a b) = (μ : Measure ℝ) (Set.Ioc a b ∩ Set.Ioo 0 c) := by
      have hsplit := measure_inter_add_sdiff (Set.Ioc a b) (μ := (μ : Measure ℝ)) hmeas
      have hdiff : (μ : Measure ℝ) (Set.Ioc a b \ Set.Ioo 0 c) = 0 :=
        measure_mono_null (Set.sdiff_subset_compl _ _) hcompl_zero
      rw [← hsplit, hdiff, add_zero]
    have ha_int : azdMeasure q₁ q₂ (Set.Ioc a b) =
        azdMeasure q₁ q₂ (Set.Ioc a b ∩ Set.Ioo 0 c) := by
      have hsplit := measure_inter_add_sdiff (Set.Ioc a b) (μ := azdMeasure q₁ q₂) hmeas
      have hdiff : azdMeasure q₁ q₂ (Set.Ioc a b \ Set.Ioo 0 c) = 0 :=
        measure_mono_null (Set.sdiff_subset_compl _ _) hazd_compl
      rw [← hsplit, hdiff, add_zero]
    set u : ℝ := max a 0
    set v : ℝ := min b c
    have hsub1 : Set.Ioo u v ⊆ Set.Ioc a b ∩ Set.Ioo 0 c := fun x hx ↦
      ⟨⟨(le_max_left a 0).trans_lt hx.1, hx.2.le.trans (min_le_left b c)⟩,
        ⟨(le_max_right a 0).trans_lt hx.1, hx.2.trans_le (min_le_right b c)⟩⟩
    have hsub2 : Set.Ioc a b ∩ Set.Ioo 0 c ⊆ Set.Ioo u v ∪ {v} := fun x hx ↦ by
      have hux : u < x := max_lt hx.1.1 hx.2.1
      have hxv : x ≤ v := le_min hx.1.2 hx.2.2.le
      rcases eq_or_lt_of_le hxv with rfl | hlt
      · exact Or.inr rfl
      · exact Or.inl ⟨hux, hlt⟩
    have hazd_sing : azdMeasure q₁ q₂ {v} = 0 := by
      rw [azdMeasure_def, withDensity_apply _ (measurableSet_singleton v),
        Measure.restrict_singleton, Real.volume_singleton]
      simp
    have hμ_eq : (μ : Measure ℝ) (Set.Ioc a b ∩ Set.Ioo 0 c) = (μ : Measure ℝ) (Set.Ioo u v) :=
      le_antisymm ((measure_mono hsub2).trans (by
        simpa [hsingle v] using measure_union_le (μ := (μ : Measure ℝ)) (Set.Ioo u v) {v}))
        (measure_mono hsub1)
    have ha_eq : azdMeasure q₁ q₂ (Set.Ioc a b ∩ Set.Ioo 0 c) = azdMeasure q₁ q₂ (Set.Ioo u v) :=
      le_antisymm ((measure_mono hsub2).trans (by
        simpa [hazd_sing] using measure_union_le (μ := azdMeasure q₁ q₂) (Set.Ioo u v) {v}))
        (measure_mono hsub1)
    rw [hμ_int, ha_int, hμ_eq, ha_eq]
    rcases lt_or_ge u v with huv | hvu
    · exact hIoo_sub (le_max_right a 0) huv (min_le_right b c)
    · rw [Set.Ioo_eq_empty hvu.not_gt, measure_empty, measure_empty]
  exact ⟨Measure.ext_of_Ioc_finite (μ : Measure ℝ) (azdMeasure q₁ q₂) huniv hIoc_all, hprob⟩

private lemma exists_indexSeq_of_ratios {q₁ q₂ : ℝ} (hq₂ : 0 ≤ q₂) (hq₂le : q₂ ≤ 1 / 2)
    (hq : q₁ + q₂ = 1) :
    ∃ nSeq : ℕ → ℕ × ℕ,
      Tendsto (fun k ↦ (nSeq k).1 + (nSeq k).2) atTop atTop ∧
      Tendsto (fun k ↦ ((nSeq k).1 : ℝ) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ)) atTop (𝓝 q₁) ∧
      Tendsto (fun k ↦ ((nSeq k).2 : ℝ) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ)) atTop (𝓝 q₂) ∧
      ∀ k : ℕ, (nSeq k).2 ≤ (nSeq k).1 + 1 := by
  let m : ℕ → ℕ := fun k ↦ ⌊q₂ * ((k + 2 : ℕ) : ℝ)⌋₊
  let nSeq : ℕ → ℕ × ℕ := fun k ↦ ((k + 2) - m k, m k)
  have hm_le : ∀ k : ℕ, m k ≤ (k + 2) / 2 := fun k ↦ by
    have h1 : (m k : ℝ) ≤ ((k + 2 : ℕ) : ℝ) / 2 :=
      (Nat.floor_le (mul_nonneg hq₂ (Nat.cast_nonneg _))).trans
        (by nlinarith [Nat.cast_nonneg (α := ℝ) (k + 2)])
    have h2 : 2 * m k ≤ k + 2 := by
      exact_mod_cast (by linarith : (2 : ℝ) * (m k : ℝ) ≤ ((k + 2 : ℕ) : ℝ))
    omega
  have hsum : ∀ k : ℕ, (nSeq k).1 + (nSeq k).2 = k + 2 := fun k ↦ by
    have := hm_le k; dsimp only [nSeq]; omega
  have hq₂t : Tendsto (fun k ↦ ((nSeq k).2 : ℝ) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ))
      atTop (𝓝 q₂) := by
    have hinv : Tendsto (fun k : ℕ ↦ q₂ - 1 / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 q₂) := by
      have hdiv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat 2))
      simpa using (tendsto_const_nhds (x := q₂)).sub hdiv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hinv tendsto_const_nhds
      (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [hsum]
      have hkpos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hfl := Nat.lt_floor_add_one (q₂ * ((k + 2 : ℕ) : ℝ))
      rw [le_div_iff₀ hkpos, sub_mul, one_div_mul_cancel hkpos.ne']
      exact (by linarith : q₂ * ((k + 2 : ℕ) : ℝ) - 1 < ((nSeq k).2 : ℝ)).le
    · rw [hsum]
      have hkpos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      rw [div_le_iff₀ hkpos]
      exact Nat.floor_le (mul_nonneg hq₂ hkpos.le)
  refine ⟨nSeq, ?_, ?_, hq₂t, fun k ↦ by have := hm_le k; dsimp only [nSeq]; omega⟩
  · simp_rw [hsum]; exact Filter.tendsto_add_atTop_nat 2
  · have hq₁_eq : q₁ = 1 - q₂ := by linarith
    have hsub : ∀ k : ℕ, ((nSeq k).1 : ℝ) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) =
        1 - ((nSeq k).2 : ℝ) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) := fun k ↦ by
      have hpos : (0 : ℝ) < (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) := by
        rw [hsum]; positivity
      have hn1 : ((nSeq k).1 : ℝ) + ((nSeq k).2 : ℝ) = (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) := by
        push_cast; rfl
      field_simp [hpos.ne']; linarith
    simp_rw [hsub, hq₁_eq]
    exact tendsto_const_nhds.sub hq₂t

/-- `azdMeasure q₁ q₂` is a probability measure whenever `0 ≤ q₂ ≤ 1 / 2` and `q₁ + q₂ = 1`. -/
theorem isProbabilityMeasure_azdMeasure {q₁ q₂ : ℝ} (hq₂ : 0 ≤ q₂) (hq₂le : q₂ ≤ 1 / 2)
    (hq : q₁ + q₂ = 1) : IsProbabilityMeasure (azdMeasure q₁ q₂) := by
  rcases eq_or_lt_of_le hq₂ with rfl | hq₂_pos
  · have hq1 : q₁ = 1 := by linarith
    rw [hq1, azdMeasure_one_zero_eq_marchenkoPastur]
    infer_instance
  · obtain ⟨nSeq, hN, hq₁_lim, hq₂_lim, hmn⟩ := exists_indexSeq_of_ratios hq₂ hq₂le hq
    let S : Set (ProbabilityMeasure ℝ) :=
      Set.range fun k ↦ typeIIEmpiricalProbMeasure 0 0 (nSeq k).1 (nSeq k).2
    have htight : IsTightMeasureSet {((μ : ProbabilityMeasure ℝ) : Measure ℝ) | μ ∈ S} := by
      have h0 := isTightMeasureSet_range_typeIIEmpiricalMeasure (α := 0) (ν := 0)
        (by norm_num) (by norm_num) nSeq
      refine h0.subset ?_
      rintro _ ⟨μ, ⟨k, rfl⟩, rfl⟩
      exact ⟨k, (coe_typeIIEmpiricalProbMeasure _ _ _ _).symm⟩
    have hcomp : IsCompact (closure S) := isCompact_closure_of_isTightMeasureSet htight
    obtain ⟨μ, -, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq fun k ↦ subset_closure ⟨k, rfl⟩
    have hN_sub : Tendsto (fun k ↦ (nSeq (φ k)).1 + (nSeq (φ k)).2) atTop atTop :=
      hN.comp hφ_mono.tendsto_atTop
    have hμ_sub : Tendsto (fun k ↦ typeIIEmpiricalProbMeasure 0 0
        (nSeq (φ k)).1 (nSeq (φ k)).2) atTop (𝓝 μ) := hφ_lim
    have hsupp := measure_compl_Icc_zero_four_eq_zero_of_tendsto (α := 0) (ν := 0)
      (by norm_num) (by norm_num) (nSeq ∘ φ) hN_sub hμ_sub
    have hcub : ∀ z : ℂ, z ∉ ((↑) : ℝ → ℂ) '' Set.Icc (0 : ℝ) 4 →
        let S := -resolventTransform (μ : Measure ℝ) z
        z ^ 2 * S ^ 3 - z ^ 2 * S ^ 2 + (q₁ : ℂ) * z * S + (q₂ : ℂ) = 0 := fun z hz ↦
      resolventTransform_subseq_cubic_eq (α := 0) (ν := 0) (by norm_num) (by norm_num) (nSeq ∘ φ)
        hN_sub (hq₁_lim.comp hφ_mono.tendsto_atTop) (hq₂_lim.comp hφ_mono.tendsto_atTop)
        (Eventually.of_forall fun k ↦ hmn (φ k)) hμ_sub hz
    exact (azdMeasure_eq_of_cubic (by linarith) hq₂_pos hq hsupp hcub).2

/-- Total integral of the asymptotic zero density: `∫ x, azdDensity q₁ q₂ x = 1`. -/
theorem integral_azdDensity_eq_one {q₁ q₂ : ℝ} (hq₂ : 0 ≤ q₂) (hq₂le : q₂ ≤ 1 / 2)
    (hq : q₁ + q₂ = 1) : ∫ x : ℝ, azdDensity q₁ q₂ x = 1 := by
  have : IsProbabilityMeasure (azdMeasure q₁ q₂) := isProbabilityMeasure_azdMeasure hq₂ hq₂le hq
  have h1 : (azdMeasure q₁ q₂) Set.univ = 1 := measure_univ
  rw [azdMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  have hlint : ∫⁻ x : ℝ, ENNReal.ofReal (azdDensity q₁ q₂ x) = 1 := h1
  have haes : AEStronglyMeasurable (azdDensity q₁ q₂) volume := by
    have hIoo : AEStronglyMeasurable (azdDensity q₁ q₂)
        (volume.restrict (Set.Ioo 0 (azdUpperEndpoint q₁ q₂))) :=
      continuousOn_azdDensity.aestronglyMeasurable measurableSet_Ioo
    have hfun : azdDensity q₁ q₂ =
        Set.indicator (Set.Ioo 0 (azdUpperEndpoint q₁ q₂)) (azdDensity q₁ q₂) := by
      ext x; by_cases hx : x ∈ Set.Ioo 0 (azdUpperEndpoint q₁ q₂) <;> simp [hx]
    rw [hfun]
    exact (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr hIoo
  have hint : Integrable (azdDensity q₁ q₂) volume := by
    refine ⟨haes, ?_⟩
    change ∫⁻ x : ℝ, ‖azdDensity q₁ q₂ x‖ₑ < ∞
    have heq : ∫⁻ x : ℝ, ‖azdDensity q₁ q₂ x‖ₑ = ∫⁻ x : ℝ, ENNReal.ofReal (azdDensity q₁ q₂ x) :=
      lintegral_congr fun x ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (azdDensity_nonneg hq₂ hq x)]
    rw [heq, hlint]; exact ENNReal.one_lt_top
  have hof := ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun x ↦ azdDensity_nonneg hq₂ hq x)
  rw [hlint] at hof
  have hnn : 0 ≤ ∫ x : ℝ, azdDensity q₁ q₂ x :=
    integral_nonneg (azdDensity_nonneg hq₂ hq)
  have htoReal := congrArg ENNReal.toReal hof
  simpa [ENNReal.toReal_ofReal hnn] using htoReal

/-- `azdMeasure q₁ q₂` packaged as a `ProbabilityMeasure ℝ`. -/
def azdProbMeasure {q₁ q₂ : ℝ} (hq₂ : 0 ≤ q₂) (hq₂le : q₂ ≤ 1 / 2) (hq : q₁ + q₂ = 1) :
    ProbabilityMeasure ℝ :=
  ⟨azdMeasure q₁ q₂, isProbabilityMeasure_azdMeasure hq₂ hq₂le hq⟩

/-- Coercion of `azdProbMeasure` to `Measure ℝ`. -/
@[simp]
theorem coe_azdProbMeasure {q₁ q₂ : ℝ} (hq₂ : 0 ≤ q₂) (hq₂le : q₂ ≤ 1 / 2) (hq : q₁ + q₂ = 1) :
    (azdProbMeasure hq₂ hq₂le hq : Measure ℝ) = azdMeasure q₁ q₂ := by
  rw [azdProbMeasure, ProbabilityMeasure.coe_mk]

/-- **Theorem `\label{II_AZD}` (lines 703–729)**: for `-1 < α`, `-1 < α + ν`, and any multi-index
sequence `(nSeq k)` with `n₁ + n₂ → ∞`, `n₁ / (n₁ + n₂) → q₁`, `n₂ / (n₁ + n₂) → q₂`, and
eventually `n₂ ≤ n₁ + 1`, the empirical zero measures `typeIIEmpiricalProbMeasure α ν n₁ n₂`
converge weakly to `azdProbMeasure`. -/
theorem tendsto_typeIIEmpiricalProbMeasure {α ν q₁ q₂ : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    (hq₂ : 0 ≤ q₂) (hq₂le : q₂ ≤ 1 / 2) (hq : q₁ + q₂ = 1) (nSeq : ℕ → ℕ × ℕ)
    (hN : Tendsto (fun k ↦ (nSeq k).1 + (nSeq k).2) atTop atTop)
    (hq₁_lim : Tendsto (fun k ↦ ((nSeq k).1 : ℝ) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ))
      atTop (𝓝 q₁))
    (hq₂_lim : Tendsto (fun k ↦ ((nSeq k).2 : ℝ) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ))
      atTop (𝓝 q₂))
    (hmn : ∀ᶠ k in atTop, (nSeq k).2 ≤ (nSeq k).1 + 1) :
    Tendsto (fun k ↦ typeIIEmpiricalProbMeasure α ν (nSeq k).1 (nSeq k).2)
      atTop (𝓝 (azdProbMeasure hq₂ hq₂le hq)) := by
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  let S : Set (ProbabilityMeasure ℝ) :=
    Set.range fun k ↦ typeIIEmpiricalProbMeasure α ν (nSeq (ns k)).1 (nSeq (ns k)).2
  have htight : IsTightMeasureSet {((μ : ProbabilityMeasure ℝ) : Measure ℝ) | μ ∈ S} := by
    have h0 := isTightMeasureSet_range_typeIIEmpiricalMeasure (α := α) (ν := ν) hα hαν (nSeq ∘ ns)
    refine h0.subset ?_
    rintro _ ⟨μ, ⟨k, rfl⟩, rfl⟩
    exact ⟨k, (coe_typeIIEmpiricalProbMeasure _ _ _ _).symm⟩
  have hcomp : IsCompact (closure S) := isCompact_closure_of_isTightMeasureSet htight
  obtain ⟨μ, -, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq fun k ↦ subset_closure ⟨k, rfl⟩
  have hcomp_lim : Tendsto (ns ∘ φ) atTop atTop := hns.comp hφ_mono.tendsto_atTop
  have hN_sub : Tendsto (fun k ↦ (nSeq (ns (φ k))).1 + (nSeq (ns (φ k))).2) atTop atTop :=
    hN.comp hcomp_lim
  have hq₁_sub := hq₁_lim.comp hcomp_lim
  have hq₂_sub := hq₂_lim.comp hcomp_lim
  have hmn_sub : ∀ᶠ k in atTop, (nSeq (ns (φ k))).2 ≤ (nSeq (ns (φ k))).1 + 1 :=
    hcomp_lim.eventually hmn
  have hμ_sub : Tendsto (fun k ↦ typeIIEmpiricalProbMeasure α ν
      (nSeq (ns (φ k))).1 (nSeq (ns (φ k))).2) atTop (𝓝 μ) := hφ_lim
  have hμ_eq : (μ : Measure ℝ) = azdMeasure q₁ q₂ := by
    rcases eq_or_lt_of_le hq₂ with rfl | hq₂_pos
    · have hq1 : q₁ = 1 := by linarith
      subst hq1
      rw [azdMeasure_one_zero_eq_marchenkoPastur]
      exact eq_marchenkoPastur_one_of_tendsto hα hαν (fun k ↦ nSeq (ns (φ k))) hN_sub hq₁_sub
        hq₂_sub hmn_sub hμ_sub
    · have hsupp := measure_compl_Icc_zero_four_eq_zero_of_tendsto hα hαν
        (fun k ↦ nSeq (ns (φ k))) hN_sub hμ_sub
      have hcub : ∀ z : ℂ, z ∉ ((↑) : ℝ → ℂ) '' Set.Icc (0 : ℝ) 4 →
          let S := -resolventTransform (μ : Measure ℝ) z
          z ^ 2 * S ^ 3 - z ^ 2 * S ^ 2 + (q₁ : ℂ) * z * S + (q₂ : ℂ) = 0 := fun z hz ↦
        resolventTransform_subseq_cubic_eq hα hαν (fun k ↦ nSeq (ns (φ k))) hN_sub hq₁_sub
          hq₂_sub hmn_sub hμ_sub hz
      exact (azdMeasure_eq_of_cubic (by linarith) hq₂_pos hq hsupp hcub).1
  have hμ_prob : μ = azdProbMeasure hq₂ hq₂le hq :=
    ProbabilityMeasure.toMeasure_injective (by simpa [coe_azdProbMeasure] using hμ_eq)
  exact ⟨φ, hμ_prob ▸ hφ_lim⟩

private lemma isPreconnected_compl_ofReal_Icc (c : ℝ) :
    IsPreconnected (Complex.ofReal '' Set.Icc (0 : ℝ) c)ᶜ := by
  let A₁ : Set ℂ := {w : ℂ | 0 < w.im}
  let A₂ : Set ℂ := {w : ℂ | w.im < 0}
  let A₃ : Set ℂ := {w : ℂ | w.re < 0}
  let A₄ : Set ℂ := {w : ℂ | c < w.re}
  have hA₁ : IsPreconnected A₁ := ((convex_Ioi (0 : ℝ)).linear_preimage Complex.imLm).isPreconnected
  have hA₂ : IsPreconnected A₂ := ((convex_Iio (0 : ℝ)).linear_preimage Complex.imLm).isPreconnected
  have hA₃ : IsPreconnected A₃ := ((convex_Iio (0 : ℝ)).linear_preimage Complex.reLm).isPreconnected
  have hA₄ : IsPreconnected A₄ := ((convex_Ioi c).linear_preimage Complex.reLm).isPreconnected
  have h13 : IsPreconnected (A₁ ∪ A₃) := hA₁.union' ⟨-1 + I, by simp [A₁], by simp [A₃]⟩ hA₃
  have h132 : IsPreconnected ((A₁ ∪ A₃) ∪ A₂) :=
    h13.union' ⟨-1 - I, Or.inr (by simp [A₃]), by simp [A₂]⟩ hA₂
  have h1324 : IsPreconnected (((A₁ ∪ A₃) ∪ A₂) ∪ A₄) :=
    h132.union' ⟨(c + 1 : ℂ) + I, Or.inl (Or.inl (by simp [A₁])), by simp [A₄]⟩ hA₄
  have heq : (Complex.ofReal '' Set.Icc (0 : ℝ) c)ᶜ = ((A₁ ∪ A₃) ∪ A₂) ∪ A₄ := by
    ext w
    simp only [Set.mem_compl_iff, Set.mem_image, Set.mem_Icc, Set.mem_union, A₁, A₂, A₃, A₄,
      Set.mem_ofPred_eq]
    constructor
    · intro hw
      rcases lt_trichotomy w.im 0 with him | him | him
      · exact Or.inl (Or.inr him)
      · have hw_re : ¬(0 ≤ w.re ∧ w.re ≤ c) := fun h ↦
          hw ⟨w.re, h, Complex.ext rfl (by simp [him])⟩
        rcases lt_or_ge w.re 0 with hre | hre
        · exact Or.inl (Or.inl (Or.inr hre))
        · exact Or.inr (lt_of_not_ge fun hc ↦ hw_re ⟨hre, hc⟩)
      · exact Or.inl (Or.inl (Or.inl him))
    · rintro (((hw1 | hw3) | hw2) | hw4) ⟨x, ⟨hx0, hxc⟩, rfl⟩
      · simp at hw1
      · simp only [Complex.ofReal_re] at hw3; linarith
      · simp at hw2
      · simp only [Complex.ofReal_re] at hw4; linarith
  rwa [heq]

/-- **Cubic Stieltjes equation for `azdMeasure q₁ q₂` (Lemma `II_alg_eq`)**: for `0 ≤ q₂ ≤ 1 / 2`
and `q₁ + q₂ = 1`, `S = -resolventTransform (azdMeasure q₁ q₂) z` satisfies
`z^2 S^3 - z^2 S^2 + q₁ z S + q₂ = 0` for all `z ∉ [0, c_{q₁, q₂}]`. -/
theorem resolventTransform_azdMeasure_cubic_eq {q₁ q₂ : ℝ} (hq₂ : 0 ≤ q₂) (hq₂le : q₂ ≤ 1 / 2)
    (hq : q₁ + q₂ = 1) {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (0 : ℝ) (azdUpperEndpoint q₁ q₂)) :
    let S := -resolventTransform (azdMeasure q₁ q₂) z
    z ^ 2 * S ^ 3 - z ^ 2 * S ^ 2 + (q₁ : ℂ) * z * S + (q₂ : ℂ) = 0 := by
  have : IsProbabilityMeasure (azdMeasure q₁ q₂) := isProbabilityMeasure_azdMeasure hq₂ hq₂le hq
  obtain ⟨nSeq, hN, hq₁_lim, hq₂_lim, hmn⟩ := exists_indexSeq_of_ratios hq₂ hq₂le hq
  have hμ := tendsto_typeIIEmpiricalProbMeasure (α := 0) (ν := 0) (by norm_num) (by norm_num)
    hq₂ hq₂le hq nSeq hN hq₁_lim hq₂_lim (Eventually.of_forall hmn)
  let c : ℝ := azdUpperEndpoint q₁ q₂
  let Ω : Set ℂ := (Complex.ofReal '' Set.Icc (0 : ℝ) c)ᶜ
  have hΩ_open : IsOpen Ω := by
    rw [isOpen_compl_iff, show Complex.ofReal '' Set.Icc (0 : ℝ) c =
      algebraMap ℝ ℂ '' Set.Icc (0 : ℝ) c by rfl]
    exact (Topology.IsClosedEmbedding.isClosed_iff_image_isClosed
      (algebraMap_isometry ℝ ℂ).isClosedEmbedding).mp isClosed_Icc
  have hΩ_pre : IsPreconnected Ω := isPreconnected_compl_ofReal_Icc c
  have hsupp : (azdMeasure q₁ q₂).support ⊆ Set.Icc (0 : ℝ) c :=
    Measure.support_subset_of_isClosed isClosed_Icc (azdMeasure_compl_Icc_eq_zero q₁ q₂)
  let S : ℂ → ℂ := fun w ↦ -resolventTransform (azdMeasure q₁ q₂) w
  have hS_an : AnalyticOnNhd ℂ S Ω := by
    have hdiff : DifferentiableOn ℂ (resolventTransform (azdMeasure q₁ q₂)) Ω := by
      refine MeasureTheory.analyticOn_resolventTransform.differentiableOn.mono fun w hw hmem ↦ ?_
      rw [Complex.coe_algebraMap] at hmem
      exact hw (Set.image_mono hsupp hmem)
    exact hdiff.neg.analyticOnNhd hΩ_open
  let F : ℂ → ℂ := fun w ↦ w ^ 2 * S w ^ 3 - w ^ 2 * S w ^ 2 + (q₁ : ℂ) * w * S w + (q₂ : ℂ)
  have hF_an : AnalyticOnNhd ℂ F Ω :=
    ((((analyticOnNhd_id.pow 2).mul (hS_an.pow 3)).sub
      ((analyticOnNhd_id.pow 2).mul (hS_an.pow 2))).add
      (((analyticOnNhd_const.mul analyticOnNhd_id).mul hS_an))).add analyticOnNhd_const
  have hU_cubic : ∀ w : ℂ, 0 < w.im → F w = 0 := fun w hw ↦ by
    have hcub := resolventTransform_subseq_cubic_eq (α := 0) (ν := 0) (by norm_num) (by norm_num)
      nSeq hN hq₁_lim hq₂_lim (Eventually.of_forall hmn) hμ
      (Complex.notMem_image_ofReal_of_im_ne_zero hw.ne')
    simpa [F, S, coe_azdProbMeasure] using hcub
  have hF_ev : F =ᶠ[𝓝 I] 0 := by
    have hU : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
    filter_upwards [hU.mem_nhds (by simp : (0 : ℝ) < (I : ℂ).im)] with w hw
    exact hU_cubic w hw
  exact hF_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hΩ_pre
    (Complex.notMem_image_ofReal_of_im_ne_zero (by simp)) hF_ev hz

end MainTheorem

end Papers.arxiv_2211_04858

end

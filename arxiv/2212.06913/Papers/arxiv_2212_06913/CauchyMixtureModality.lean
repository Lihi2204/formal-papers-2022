module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manfred Marvin Marchione and Enzo Orsingher, "Pseudoprocesses related to higher-order equations
of vibrations of rods", arXiv:2212.06913 (v1), https://arxiv.org/abs/2212.06913. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Probability.Distributions.Cauchy

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Order.IntermediateValue

/-!
# Modality and Inflection Analysis of Symmetric and Asymmetric Cauchy Mixtures

Formalizes the probability density function of the two-component Cauchy mixture arising from
subordinating a symmetric or asymmetric fractional Fresnel pseudoprocess of order $2\alpha$
($\alpha > 1$) by an independent stable subordinator of index $1 / \alpha$, and proves the
complete stationary-point, unimodality/bimodality, and stationary-inflection-point theorems under
standard Lean axioms:

- `Papers.arxiv_2212_06913.cos_pi_div_two_mul_pos` and
  `Papers.arxiv_2212_06913.cauchyMixturePDF`:
  the $(p, 1 - p)$ mixture density with locations $\pm t \sin(\pi / (2\alpha))$ and scale
  $t \cos(\pi / (2\alpha))$, proved nonnegative, integrable with unit total mass, equal to the
  convex combination of `ProbabilityTheory.cauchyPDFReal` densities, and equal to its rational
  combined form.
- `Papers.arxiv_2212_06913.symmetricCauchyMixture_bimodal` and
  `Papers.arxiv_2212_06913.symmetricCauchyMixture_unimodal`: the sharp modality dichotomy for
  the symmetric mixture ($p = 1 / 2$), which is bimodal with global maxima at
  $\pm t \sqrt{2 \sin(\pi / (2\alpha)) - 1}$ and a strict local minimum at $0$ for
  $1 < \alpha < 3$ (including the classical case $\alpha = 2$ with modes $\pm t\sqrt{\sqrt{2}-1}$),
  and strictly unimodal with unique global maximum at $0$ for $\alpha \ge 3$.
- `Papers.arxiv_2212_06913.deriv_cauchyMixturePDF`,
  `Papers.arxiv_2212_06913.iteratedDeriv_two_cauchyMixturePDF_asymmetricInflection`,
  `Papers.arxiv_2212_06913.deriv_cauchyMixturePDF_critical`, and
  `Papers.arxiv_2212_06913.asymmetricCauchyMixture_critical_inflection_and_mode`: exact first
  and second derivative formulas for the asymmetric mixture ($1 < \alpha < 2$), construction of
  the critical exponent $\alpha^* = \pi / (2 \arccos(1 / \sqrt{3}))$ and weights
  $p_\pm = (\sqrt{2} \mp 1) / (2\sqrt{2})$, factorization of the first derivative into a
  double root at the stationary inflection point $x_0 = \pm t / \sqrt{3}$ and a strictly
  monotone cubic factor whose unique root is the unique global maximum of the density.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal

namespace Papers.arxiv_2212_06913

/-! ### Trigonometric and Denominator Positivity Preliminaries -/

private lemma pi_div_two_mul_mem_Ioo {α : ℝ} (hα : 1 < α) :
    Real.pi / (2 * α) ∈ Ioo 0 (Real.pi / 2) :=
  ⟨div_pos Real.pi_pos (by positivity),
    div_lt_div_of_pos_left Real.pi_pos zero_lt_two (by linarith)⟩

/-- For `1 < α`, `0 < cos (π / (2 * α))`. -/
theorem cos_pi_div_two_mul_pos {α : ℝ} (hα : 1 < α) :
    0 < Real.cos (Real.pi / (2 * α)) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [(pi_div_two_mul_mem_Ioo hα).1, Real.pi_pos],
    (pi_div_two_mul_mem_Ioo hα).2⟩

private lemma sin_pi_div_two_mul_pos {α : ℝ} (hα : 1 < α) :
    0 < Real.sin (Real.pi / (2 * α)) :=
  Real.sin_pos_of_pos_of_lt_pi (pi_div_two_mul_mem_Ioo hα).1
    (lt_trans (pi_div_two_mul_mem_Ioo hα).2 (by linarith [Real.pi_pos]))

private lemma sin_pi_div_two_mul_lt_one {α : ℝ} (hα : 1 < α) :
    Real.sin (Real.pi / (2 * α)) < 1 := by
  rw [← Real.sin_pi_div_two]
  exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
    (by linarith [(pi_div_two_mul_mem_Ioo hα).1, Real.pi_pos]) le_rfl
    (pi_div_two_mul_mem_Ioo hα).2

private lemma cos_pi_div_eq_one_sub_two_sq_sin (α : ℝ) :
    Real.cos (Real.pi / α) = 1 - 2 * Real.sin (Real.pi / (2 * α)) ^ 2 := by
  have h : Real.pi / α = 2 * (Real.pi / (2 * α)) := by ring
  rw [h, Real.cos_two_mul']
  linarith [Real.sin_sq_add_cos_sq (Real.pi / (2 * α))]

private lemma cos_pi_div_eq_two_sq_cos_sub_one (α : ℝ) :
    Real.cos (Real.pi / α) = 2 * Real.cos (Real.pi / (2 * α)) ^ 2 - 1 := by
  have h : Real.pi / α = 2 * (Real.pi / (2 * α)) := by ring
  rw [h, Real.cos_two_mul]

/-- The quadratic denominator `x ^ 2 + t ^ 2 - 2 * x * t * sin (π / (2 * α))` is strictly positive
for `1 < α` and `0 < t`. -/
theorem cauchyMixtureQuad_sub_pos {α t : ℝ} (hα : 1 < α) (ht : 0 < t) (x : ℝ) :
    0 < x ^ 2 + t ^ 2 - 2 * x * t * Real.sin (Real.pi / (2 * α)) := by
  have hcos : 0 < t * Real.cos (Real.pi / (2 * α)) := mul_pos ht (cos_pi_div_two_mul_pos hα)
  have hsc := Real.sin_sq_add_cos_sq (Real.pi / (2 * α))
  have hid : x ^ 2 + t ^ 2 - 2 * x * t * Real.sin (Real.pi / (2 * α)) =
      (x - t * Real.sin (Real.pi / (2 * α))) ^ 2 + (t * Real.cos (Real.pi / (2 * α))) ^ 2 := by
    calc
      x ^ 2 + t ^ 2 - 2 * x * t * Real.sin (Real.pi / (2 * α))
          = x ^ 2 + t ^ 2 * (Real.sin (Real.pi / (2 * α)) ^ 2 +
              Real.cos (Real.pi / (2 * α)) ^ 2) - 2 * x * t * Real.sin (Real.pi / (2 * α)) := by
            rw [hsc, mul_one]
      _ = (x - t * Real.sin (Real.pi / (2 * α))) ^ 2 +
            (t * Real.cos (Real.pi / (2 * α))) ^ 2 := by ring
  rw [hid]
  positivity

/-- The quadratic denominator `x ^ 2 + t ^ 2 + 2 * x * t * sin (π / (2 * α))` is strictly positive
for `1 < α` and `0 < t`. -/
theorem cauchyMixtureQuad_add_pos {α t : ℝ} (hα : 1 < α) (ht : 0 < t) (x : ℝ) :
    0 < x ^ 2 + t ^ 2 + 2 * x * t * Real.sin (Real.pi / (2 * α)) := by
  have h := cauchyMixtureQuad_sub_pos hα ht (-x)
  linarith [show (-x) ^ 2 + t ^ 2 - 2 * (-x) * t * Real.sin (Real.pi / (2 * α)) =
    x ^ 2 + t ^ 2 + 2 * x * t * Real.sin (Real.pi / (2 * α)) by ring]

/-- Factorization of the quartic denominator `x ^ 4 + t ^ 4 + 2 * x ^ 2 * t ^ 2 * cos (π / α)`
into the two Cauchy quadratic denominators. -/
theorem cauchyMixtureDenom_eq_mul (α t x : ℝ) :
    x ^ 4 + t ^ 4 + 2 * x ^ 2 * t ^ 2 * Real.cos (Real.pi / α) =
      (x ^ 2 + t ^ 2 - 2 * x * t * Real.sin (Real.pi / (2 * α))) *
        (x ^ 2 + t ^ 2 + 2 * x * t * Real.sin (Real.pi / (2 * α))) := by
  rw [cos_pi_div_eq_one_sub_two_sq_sin]
  ring

/-- The quartic denominator `x ^ 4 + t ^ 4 + 2 * x ^ 2 * t ^ 2 * cos (π / α)` is strictly positive
for `1 < α` and `0 < t`. -/
theorem cauchyMixtureDenom_pos {α t : ℝ} (hα : 1 < α) (ht : 0 < t) (x : ℝ) :
    0 < x ^ 4 + t ^ 4 + 2 * x ^ 2 * t ^ 2 * Real.cos (Real.pi / α) := by
  rw [cauchyMixtureDenom_eq_mul]
  exact mul_pos (cauchyMixtureQuad_sub_pos hα ht x) (cauchyMixtureQuad_add_pos hα ht x)

/-! ### Cauchy Mixture Probability Density Function -/

/-- Probability density function of the two-component Cauchy mixture with mixing weight `p`,
locations `± t * sin (π / (2 * α))`, and common scale `t * cos (π / (2 * α))`. -/
noncomputable def cauchyMixturePDF (α p t x : ℝ) : ℝ :=
  (t * Real.cos (Real.pi / (2 * α)) / Real.pi) *
    (p / (x ^ 2 + t ^ 2 - 2 * x * t * Real.sin (Real.pi / (2 * α))) +
      (1 - p) / (x ^ 2 + t ^ 2 + 2 * x * t * Real.sin (Real.pi / (2 * α))))

/-- Definitional unfolding of `cauchyMixturePDF`. -/
theorem cauchyMixturePDF_def (α p t x : ℝ) :
    cauchyMixturePDF α p t x =
      (t * Real.cos (Real.pi / (2 * α)) / Real.pi) *
        (p / (x ^ 2 + t ^ 2 - 2 * x * t * Real.sin (Real.pi / (2 * α))) +
          (1 - p) / (x ^ 2 + t ^ 2 + 2 * x * t * Real.sin (Real.pi / (2 * α)))) :=
  rfl

/-- `cauchyMixturePDF` is the `(p, 1 - p)` convex combination of two
`ProbabilityTheory.cauchyPDFReal` densities with opposite locations `± t * sin (π / (2 * α))`
and scale `t * cos (π / (2 * α))`. -/
theorem cauchyMixturePDF_eq_cauchyPDFReal {α t : ℝ} (hα : 1 < α) (ht : 0 < t) (p x : ℝ) :
    cauchyMixturePDF α p t x =
      p * ProbabilityTheory.cauchyPDFReal (t * Real.sin (Real.pi / (2 * α)))
        ⟨t * Real.cos (Real.pi / (2 * α)), (mul_pos ht (cos_pi_div_two_mul_pos hα)).le⟩ x +
      (1 - p) * ProbabilityTheory.cauchyPDFReal (-t * Real.sin (Real.pi / (2 * α)))
        ⟨t * Real.cos (Real.pi / (2 * α)), (mul_pos ht (cos_pi_div_two_mul_pos hα)).le⟩ x := by
  set γ : ℝ≥0 := ⟨t * Real.cos (Real.pi / (2 * α)), (mul_pos ht (cos_pi_div_two_mul_pos hα)).le⟩
  have hsc := Real.sin_sq_add_cos_sq (Real.pi / (2 * α))
  rw [cauchyMixturePDF_def, ProbabilityTheory.cauchyPDFReal_def _ γ,
    ProbabilityTheory.cauchyPDFReal_def _ γ]
  have hd1 : (x - t * Real.sin (Real.pi / (2 * α))) ^ 2 + (γ : ℝ) ^ 2 =
      x ^ 2 + t ^ 2 - 2 * x * t * Real.sin (Real.pi / (2 * α)) := by
    dsimp only [γ]
    calc
      (x - t * Real.sin (Real.pi / (2 * α))) ^ 2 + (t * Real.cos (Real.pi / (2 * α))) ^ 2
          = x ^ 2 + t ^ 2 * (Real.sin (Real.pi / (2 * α)) ^ 2 +
              Real.cos (Real.pi / (2 * α)) ^ 2) - 2 * x * t * Real.sin (Real.pi / (2 * α)) := by
            ring
      _ = x ^ 2 + t ^ 2 - 2 * x * t * Real.sin (Real.pi / (2 * α)) := by rw [hsc, mul_one]
  have hd2 : (x - -t * Real.sin (Real.pi / (2 * α))) ^ 2 + (γ : ℝ) ^ 2 =
      x ^ 2 + t ^ 2 + 2 * x * t * Real.sin (Real.pi / (2 * α)) := by
    dsimp only [γ]
    calc
      (x - -t * Real.sin (Real.pi / (2 * α))) ^ 2 + (t * Real.cos (Real.pi / (2 * α))) ^ 2
          = x ^ 2 + t ^ 2 * (Real.sin (Real.pi / (2 * α)) ^ 2 +
              Real.cos (Real.pi / (2 * α)) ^ 2) + 2 * x * t * Real.sin (Real.pi / (2 * α)) := by
            ring
      _ = x ^ 2 + t ^ 2 + 2 * x * t * Real.sin (Real.pi / (2 * α)) := by rw [hsc, mul_one]
  rw [hd1, hd2]
  have hγ_val : (γ : ℝ) = t * Real.cos (Real.pi / (2 * α)) := rfl
  rw [hγ_val]
  have hq1 := (cauchyMixtureQuad_sub_pos hα ht x).ne'
  have hq2 := (cauchyMixtureQuad_add_pos hα ht x).ne'
  field_simp [Real.pi_ne_zero, hq1, hq2]

/-- For `1 < α`, `0 < t`, and `p ∈ [0, 1]`, `cauchyMixturePDF` is strictly positive everywhere. -/
theorem cauchyMixturePDF_pos {α p t : ℝ} (hα : 1 < α) (ht : 0 < t)
    (hp : p ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    0 < cauchyMixturePDF α p t x := by
  rw [cauchyMixturePDF_def]
  have hpre : 0 < t * Real.cos (Real.pi / (2 * α)) / Real.pi :=
    div_pos (mul_pos ht (cos_pi_div_two_mul_pos hα)) Real.pi_pos
  have hq1 := cauchyMixtureQuad_sub_pos hα ht x
  have hq2 := cauchyMixtureQuad_add_pos hα ht x
  have hsum : 0 < p / (x ^ 2 + t ^ 2 - 2 * x * t * Real.sin (Real.pi / (2 * α))) +
      (1 - p) / (x ^ 2 + t ^ 2 + 2 * x * t * Real.sin (Real.pi / (2 * α))) := by
    rcases eq_or_lt_of_le hp.1 with rfl | hp0
    · simp only [zero_div, sub_zero, zero_add]
      exact div_pos zero_lt_one hq2
    · exact add_pos_of_pos_of_nonneg (div_pos hp0 hq1)
        (div_nonneg (sub_nonneg.mpr hp.2) hq2.le)
  exact mul_pos hpre hsum

/-- For `1 < α`, `0 < t`, and `p ∈ [0, 1]`, `cauchyMixturePDF` is nonnegative everywhere. -/
theorem cauchyMixturePDF_nonneg {α p t : ℝ} (hα : 1 < α) (ht : 0 < t)
    (hp : p ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    0 ≤ cauchyMixturePDF α p t x :=
  (cauchyMixturePDF_pos hα ht hp x).le

/-- `cauchyMixturePDF α p t` is Lebesgue integrable on `ℝ` for `1 < α` and `0 < t`. -/
theorem integrable_cauchyMixturePDF {α t : ℝ} (hα : 1 < α) (ht : 0 < t) (p : ℝ) :
    Integrable (cauchyMixturePDF α p t) := by
  have hfun : cauchyMixturePDF α p t = fun x =>
      p * ProbabilityTheory.cauchyPDFReal (t * Real.sin (Real.pi / (2 * α)))
        ⟨t * Real.cos (Real.pi / (2 * α)), (mul_pos ht (cos_pi_div_two_mul_pos hα)).le⟩ x +
      (1 - p) * ProbabilityTheory.cauchyPDFReal (-t * Real.sin (Real.pi / (2 * α)))
        ⟨t * Real.cos (Real.pi / (2 * α)), (mul_pos ht (cos_pi_div_two_mul_pos hα)).le⟩ x :=
    funext (cauchyMixturePDF_eq_cauchyPDFReal hα ht p)
  rw [hfun]
  exact ((ProbabilityTheory.integrable_cauchyPDFReal _).const_mul p).add
    ((ProbabilityTheory.integrable_cauchyPDFReal _).const_mul (1 - p))

/-- `cauchyMixturePDF α p t` integrates to `1` over `ℝ` for `1 < α` and `0 < t`. -/
theorem integral_cauchyMixturePDF_eq_one {α t : ℝ} (hα : 1 < α) (ht : 0 < t) (p : ℝ) :
    ∫ x, cauchyMixturePDF α p t x = 1 := by
  set γ : ℝ≥0 := ⟨t * Real.cos (Real.pi / (2 * α)), (mul_pos ht (cos_pi_div_two_mul_pos hα)).le⟩
  have hγ : γ ≠ 0 := by
    intro h
    have hval : (γ : ℝ) = 0 := congrArg NNReal.toReal h
    exact (mul_pos ht (cos_pi_div_two_mul_pos hα)).ne' hval
  have hfun : cauchyMixturePDF α p t = fun x =>
      p * ProbabilityTheory.cauchyPDFReal (t * Real.sin (Real.pi / (2 * α))) γ x +
      (1 - p) * ProbabilityTheory.cauchyPDFReal (-t * Real.sin (Real.pi / (2 * α))) γ x :=
    funext (cauchyMixturePDF_eq_cauchyPDFReal hα ht p)
  rw [hfun, integral_add ((ProbabilityTheory.integrable_cauchyPDFReal _).const_mul p)
    ((ProbabilityTheory.integrable_cauchyPDFReal _).const_mul (1 - p)),
    integral_const_mul, integral_const_mul,
    ProbabilityTheory.integral_cauchyPDFReal_eq_one _ hγ,
    ProbabilityTheory.integral_cauchyPDFReal_eq_one _ hγ]
  ring

/-- Single-fraction form of the asymmetric Cauchy mixture density. -/
theorem cauchyMixturePDF_eq_combined {α t : ℝ} (hα : 1 < α) (ht : 0 < t) (p x : ℝ) :
    cauchyMixturePDF α p t x =
      (t * Real.cos (Real.pi / (2 * α)) / Real.pi) *
        ((x ^ 2 + t ^ 2 + 2 * (2 * p - 1) * x * t * Real.sin (Real.pi / (2 * α))) /
          (x ^ 4 + t ^ 4 + 2 * x ^ 2 * t ^ 2 * Real.cos (Real.pi / α))) := by
  have hq1 := (cauchyMixtureQuad_sub_pos hα ht x).ne'
  have hq2 := (cauchyMixtureQuad_add_pos hα ht x).ne'
  rw [cauchyMixturePDF_def, cauchyMixtureDenom_eq_mul,
    show 2 * (2 * p - 1) * x * t * Real.sin (Real.pi / (2 * α)) =
      (2 * p - 1) * (2 * x * t * Real.sin (Real.pi / (2 * α))) by ring]
  set S := Real.sin (Real.pi / (2 * α))
  have h1 : p / (x ^ 2 + t ^ 2 - 2 * x * t * S) +
      (1 - p) / (x ^ 2 + t ^ 2 + 2 * x * t * S) =
      (p * (x ^ 2 + t ^ 2 + 2 * x * t * S) + (x ^ 2 + t ^ 2 - 2 * x * t * S) * (1 - p)) /
        ((x ^ 2 + t ^ 2 - 2 * x * t * S) * (x ^ 2 + t ^ 2 + 2 * x * t * S)) :=
    div_add_div p (1 - p) hq1 hq2
  rw [h1]
  congr 2
  ring

/-- Single-fraction form of the symmetric (`p = 1 / 2`) Cauchy mixture density. -/
theorem symmetricCauchyMixturePDF_eq {α t : ℝ} (hα : 1 < α) (ht : 0 < t) (x : ℝ) :
    cauchyMixturePDF α (1 / 2) t x =
      (t * Real.cos (Real.pi / (2 * α)) / Real.pi) *
        ((x ^ 2 + t ^ 2) / (x ^ 4 + t ^ 4 + 2 * x ^ 2 * t ^ 2 * Real.cos (Real.pi / α))) := by
  rw [cauchyMixturePDF_eq_combined hα ht (1 / 2) x]
  ring

/-- Specialization of the symmetric Cauchy mixture density at `α = 2`. -/
theorem cauchyMixturePDF_two_half {t : ℝ} (ht : 0 < t) (x : ℝ) :
    cauchyMixturePDF 2 (1 / 2) t x =
      (t / (Real.pi * Real.sqrt 2)) * ((x ^ 2 + t ^ 2) / (x ^ 4 + t ^ 4)) := by
  rw [symmetricCauchyMixturePDF_eq one_lt_two ht x]
  have hpi4 : Real.pi / (2 * (2 : ℝ)) = Real.pi / 4 := by ring
  have hpi2 : Real.pi / (2 : ℝ) = Real.pi / 2 := rfl
  rw [hpi4, hpi2, Real.cos_pi_div_four, Real.cos_pi_div_two]
  have hsq : Real.sqrt 2 ≠ 0 := by positivity
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [Real.pi_ne_zero, hsq]
  rw [hsq2]
  ring

/-- The symmetric Cauchy mixture density is an even function of `x`. -/
theorem symmetricCauchyMixturePDF_even (α t x : ℝ) :
    cauchyMixturePDF α (1 / 2) t (-x) = cauchyMixturePDF α (1 / 2) t x := by
  rw [cauchyMixturePDF_def, cauchyMixturePDF_def]
  ring

/-- The Cauchy mixture density is smooth (`C^∞`) on `ℝ` for `1 < α` and `0 < t`. -/
theorem contDiff_cauchyMixturePDF {α t : ℝ} (hα : 1 < α) (ht : 0 < t) (p : ℝ)
    {n : WithTop ℕ∞} :
    ContDiff ℝ n (cauchyMixturePDF α p t) := by
  have hfun : cauchyMixturePDF α p t = fun x =>
      (t * Real.cos (Real.pi / (2 * α)) / Real.pi) *
        ((x ^ 2 + t ^ 2 + 2 * (2 * p - 1) * x * t * Real.sin (Real.pi / (2 * α))) /
          (x ^ 4 + t ^ 4 + 2 * x ^ 2 * t ^ 2 * Real.cos (Real.pi / α))) :=
    funext (cauchyMixturePDF_eq_combined hα ht p)
  rw [hfun]
  have hdiv : ContDiff ℝ n (fun x =>
      (x ^ 2 + t ^ 2 + 2 * (2 * p - 1) * x * t * Real.sin (Real.pi / (2 * α))) /
        (x ^ 4 + t ^ 4 + 2 * x ^ 2 * t ^ 2 * Real.cos (Real.pi / α))) :=
    ContDiff.div (by fun_prop) (by fun_prop) fun x => (cauchyMixtureDenom_pos hα ht x).ne'
  exact ContDiff.mul contDiff_const hdiv

/-! ### First Derivative of the Asymmetric and Symmetric Cauchy Mixture Densities -/

private lemma hasDerivAt_cauchyMixtureNum (m t x : ℝ) :
    HasDerivAt (fun y : ℝ => y ^ 2 + t ^ 2 + 2 * m * y) (2 * (x + m)) x := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ 2 + t ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (t ^ 2)
  have h2 : HasDerivAt (fun y : ℝ => 2 * m * y) (2 * m) x := by
    simpa using (hasDerivAt_id' x).const_mul (2 * m)
  convert h1.add h2 using 1
  ring

private lemma hasDerivAt_cauchyMixtureDenom (c t x : ℝ) :
    HasDerivAt (fun y : ℝ => y ^ 4 + t ^ 4 + 2 * y ^ 2 * t ^ 2 * c)
      (4 * x * (x ^ 2 + t ^ 2 * c)) x := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ 4 + t ^ 4) (4 * x ^ 3) x := by
    convert (hasDerivAt_pow 4 x).add_const (t ^ 4) using 1
  have h2 : HasDerivAt (fun y : ℝ => 2 * y ^ 2 * t ^ 2 * c) (4 * x * t ^ 2 * c) x := by
    have hp2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    convert ((hp2.const_mul 2).mul_const (t ^ 2 * c)) using 1
    · ext y; ring
    · ring
  convert h1.add h2 using 1
  ring

/-- Exact first derivative of the asymmetric Cauchy mixture density. -/
theorem deriv_cauchyMixturePDF {α t : ℝ} (hα : 1 < α) (ht : 0 < t) (p x : ℝ) :
    deriv (cauchyMixturePDF α p t) x =
      (2 * t * Real.cos (Real.pi / (2 * α)) / Real.pi) *
        (((x + (2 * p - 1) * t * Real.sin (Real.pi / (2 * α))) *
            (x ^ 4 + t ^ 4 + 2 * x ^ 2 * t ^ 2 * Real.cos (Real.pi / α)) -
          2 * x * (x ^ 2 + t ^ 2 + 2 * x * t * (2 * p - 1) * Real.sin (Real.pi / (2 * α))) *
            (x ^ 2 + t ^ 2 * Real.cos (Real.pi / α))) /
          (x ^ 4 + t ^ 4 + 2 * x ^ 2 * t ^ 2 * Real.cos (Real.pi / α)) ^ 2) := by
  have hfun : cauchyMixturePDF α p t = fun y =>
      (t * Real.cos (Real.pi / (2 * α)) / Real.pi) *
        ((y ^ 2 + t ^ 2 + 2 * ((2 * p - 1) * t * Real.sin (Real.pi / (2 * α))) * y) /
          (y ^ 4 + t ^ 4 + 2 * y ^ 2 * t ^ 2 * Real.cos (Real.pi / α))) := by
    ext y
    rw [cauchyMixturePDF_eq_combined hα ht p y]
    ring
  rw [hfun]
  have hnum := hasDerivAt_cauchyMixtureNum ((2 * p - 1) * t * Real.sin (Real.pi / (2 * α))) t x
  have hden := hasDerivAt_cauchyMixtureDenom (Real.cos (Real.pi / α)) t x
  have hq := (hnum.div hden (cauchyMixtureDenom_pos hα ht x).ne').const_mul
    (t * Real.cos (Real.pi / (2 * α)) / Real.pi)
  convert hq.deriv using 1
  ring

/-- Factored first derivative of the symmetric (`p = 1 / 2`) Cauchy mixture density. -/
theorem deriv_symmetricCauchyMixturePDF {α t : ℝ} (hα : 1 < α) (ht : 0 < t) (x : ℝ) :
    deriv (cauchyMixturePDF α (1 / 2) t) x =
      -(2 * t * Real.cos (Real.pi / (2 * α)) / Real.pi) *
        (x * (x ^ 2 + (2 * Real.sin (Real.pi / (2 * α)) + 1) * t ^ 2) *
          (x ^ 2 - (2 * Real.sin (Real.pi / (2 * α)) - 1) * t ^ 2) /
          (x ^ 4 + t ^ 4 + 2 * x ^ 2 * t ^ 2 * Real.cos (Real.pi / α)) ^ 2) := by
  have hc : Real.cos (Real.pi / α) = 1 - 2 * Real.sin (Real.pi / (2 * α)) ^ 2 :=
    cos_pi_div_eq_one_sub_two_sq_sin α
  rw [deriv_cauchyMixturePDF hα ht (1 / 2) x, hc]
  ring

/-! ### Unimodality and Bimodality Dichotomy for the Symmetric Cauchy Mixture -/

/-- For `1 < α < 3`, `1 / 2 < sin (π / (2 * α))`. -/
theorem one_half_lt_sin_pi_div_two_mul {α : ℝ} (hα1 : 1 < α) (hα3 : α < 3) :
    1 / 2 < Real.sin (Real.pi / (2 * α)) := by
  rw [← Real.sin_pi_div_six]
  exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
    (by linarith [Real.pi_pos])
    (pi_div_two_mul_mem_Ioo hα1).2.le
    (div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith))

/-- For `3 ≤ α`, `sin (π / (2 * α)) ≤ 1 / 2`. -/
theorem sin_pi_div_two_mul_le_one_half {α : ℝ} (hα3 : 3 ≤ α) :
    Real.sin (Real.pi / (2 * α)) ≤ 1 / 2 := by
  have hα1 : 1 < α := by linarith
  rw [← Real.sin_pi_div_six]
  apply Real.sin_le_sin_of_le_of_le_pi_div_two
  · linarith [(pi_div_two_mul_mem_Ioo hα1).1, Real.pi_pos]
  · linarith [Real.pi_pos]
  · exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)

/-- For `1 < α < 3`, the stationary points of the symmetric Cauchy mixture density are precisely
`x = 0` and `x = ± t * √(2 * sin (π / (2 * α)) - 1)`. -/
theorem symmetricCauchyMixture_stationary_iff_of_lt_three {α t : ℝ}
    (hα1 : 1 < α) (hα3 : α < 3) (ht : 0 < t) (x : ℝ) :
    deriv (cauchyMixturePDF α (1 / 2) t) x = 0 ↔
      x = 0 ∨ x = t * Real.sqrt (2 * Real.sin (Real.pi / (2 * α)) - 1) ∨
        x = -(t * Real.sqrt (2 * Real.sin (Real.pi / (2 * α)) - 1)) := by
  rw [deriv_symmetricCauchyMixturePDF hα1 ht x]
  have hpre : -(2 * t * Real.cos (Real.pi / (2 * α)) / Real.pi) ≠ 0 := by
    have hpos : 0 < 2 * t * Real.cos (Real.pi / (2 * α)) / Real.pi :=
      div_pos (mul_pos (mul_pos zero_lt_two ht) (cos_pi_div_two_mul_pos hα1)) Real.pi_pos
    linarith
  have hden : (x ^ 4 + t ^ 4 + 2 * x ^ 2 * t ^ 2 * Real.cos (Real.pi / α)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (cauchyMixtureDenom_pos hα1 ht x).ne'
  have hmid : x ^ 2 + (2 * Real.sin (Real.pi / (2 * α)) + 1) * t ^ 2 ≠ 0 := by
    have hsin := sin_pi_div_two_mul_pos hα1
    positivity
  have h2b : 0 ≤ 2 * Real.sin (Real.pi / (2 * α)) - 1 := by
    linarith [one_half_lt_sin_pi_div_two_mul hα1 hα3]
  have hr2 : (t * Real.sqrt (2 * Real.sin (Real.pi / (2 * α)) - 1)) ^ 2 =
      (2 * Real.sin (Real.pi / (2 * α)) - 1) * t ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h2b]
    ring
  rw [mul_eq_zero, div_eq_zero_iff, mul_eq_zero, mul_eq_zero]
  simp only [hpre, hden, hmid, false_or, or_false]
  rw [← hr2, sq_sub_sq, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  tauto

/-- **Bimodality of the symmetric Cauchy mixture (`1 < α < 3`)**: the density attains its global
maximum at the two symmetric modes `± t * √(2 * sin (π / (2 * α)) - 1)` and has a strict local
minimum at `x = 0`. -/
theorem symmetricCauchyMixture_bimodal {α t : ℝ} (hα1 : 1 < α) (hα3 : α < 3) (ht : 0 < t) :
    let r := t * Real.sqrt (2 * Real.sin (Real.pi / (2 * α)) - 1)
    (∀ x ∈ Icc (-r) r, x ≠ 0 →
      cauchyMixturePDF α (1 / 2) t 0 < cauchyMixturePDF α (1 / 2) t x) ∧
    IsLocalMin (cauchyMixturePDF α (1 / 2) t) 0 ∧
    (∀ x : ℝ, cauchyMixturePDF α (1 / 2) t x ≤ cauchyMixturePDF α (1 / 2) t r) ∧
    (∀ x : ℝ, cauchyMixturePDF α (1 / 2) t x ≤ cauchyMixturePDF α (1 / 2) t (-r)) ∧
    (∀ x : ℝ, cauchyMixturePDF α (1 / 2) t x = cauchyMixturePDF α (1 / 2) t r ↔
      x = r ∨ x = -r) := by
  intro r
  set f := cauchyMixturePDF α (1 / 2) t
  have h2b : 0 < 2 * Real.sin (Real.pi / (2 * α)) - 1 := by
    linarith [one_half_lt_sin_pi_div_two_mul hα1 hα3]
  have hr_pos : 0 < r := mul_pos ht (Real.sqrt_pos.mpr h2b)
  have hr2 : r ^ 2 = (2 * Real.sin (Real.pi / (2 * α)) - 1) * t ^ 2 := by
    dsimp only [r]
    rw [mul_pow, Real.sq_sqrt h2b.le]
    ring
  have hcont : Continuous f := (contDiff_cauchyMixturePDF hα1 ht (1 / 2) (n := 0)).continuous
  have hsign : ∀ x : ℝ,
      (x < -r → 0 < deriv f x) ∧
      (x ∈ Ioo (-r) 0 → deriv f x < 0) ∧
      (x ∈ Ioo 0 r → 0 < deriv f x) ∧
      (r < x → deriv f x < 0) := by
    intro x
    dsimp only [f]
    rw [deriv_symmetricCauchyMixturePDF hα1 ht x]
    have hpre : 0 < 2 * t * Real.cos (Real.pi / (2 * α)) / Real.pi :=
      div_pos (mul_pos (mul_pos zero_lt_two ht) (cos_pi_div_two_mul_pos hα1)) Real.pi_pos
    have hden : 0 < (x ^ 4 + t ^ 4 + 2 * x ^ 2 * t ^ 2 * Real.cos (Real.pi / α)) ^ 2 :=
      sq_pos_of_pos (cauchyMixtureDenom_pos hα1 ht x)
    have hmid : 0 < x ^ 2 + (2 * Real.sin (Real.pi / (2 * α)) + 1) * t ^ 2 := by
      have hsin := sin_pi_div_two_mul_pos hα1
      positivity
    have hfac : x ^ 2 - (2 * Real.sin (Real.pi / (2 * α)) - 1) * t ^ 2 = (x - r) * (x + r) := by
      rw [← hr2]
      ring
    rw [hfac]
    refine ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_, fun hx => ?_⟩
    · have hprod : x * (x ^ 2 + (2 * Real.sin (Real.pi / (2 * α)) + 1) * t ^ 2) *
          ((x - r) * (x + r)) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hmid)
          (mul_pos_of_neg_of_neg (by linarith) (by linarith))
      exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr hpre) (div_neg_of_neg_of_pos hprod hden)
    · have hprod : 0 < x * (x ^ 2 + (2 * Real.sin (Real.pi / (2 * α)) + 1) * t ^ 2) *
          ((x - r) * (x + r)) :=
        mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hx.2 hmid)
          (mul_neg_of_neg_of_pos (by linarith [hx.2]) (by linarith [hx.1]))
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hpre) (div_pos hprod hden)
    · have hprod : x * (x ^ 2 + (2 * Real.sin (Real.pi / (2 * α)) + 1) * t ^ 2) *
          ((x - r) * (x + r)) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos hx.1 hmid)
          (mul_neg_of_neg_of_pos (by linarith [hx.2]) (by linarith [hx.1]))
      exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr hpre) (div_neg_of_neg_of_pos hprod hden)
    · have hprod : 0 < x * (x ^ 2 + (2 * Real.sin (Real.pi / (2 * α)) + 1) * t ^ 2) *
          ((x - r) * (x + r)) :=
        mul_pos (mul_pos (by linarith) hmid) (mul_pos (by linarith) (by linarith))
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hpre) (div_pos hprod hden)
  have hmono1 : StrictMonoOn f (Iic (-r)) :=
    strictMonoOn_of_deriv_pos (convex_Iic (-r)) hcont.continuousOn fun x hx =>
      (hsign x).1 (by simpa [interior_Iic] using hx)
  have hanti1 : StrictAntiOn f (Icc (-r) 0) :=
    strictAntiOn_of_deriv_neg (convex_Icc (-r) 0) hcont.continuousOn fun x hx =>
      (hsign x).2.1 (by simpa [interior_Icc] using hx)
  have hmono2 : StrictMonoOn f (Icc 0 r) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 r) hcont.continuousOn fun x hx =>
      (hsign x).2.2.1 (by simpa [interior_Icc] using hx)
  have hanti2 : StrictAntiOn f (Ici r) :=
    strictAntiOn_of_deriv_neg (convex_Ici r) hcont.continuousOn fun x hx =>
      (hsign x).2.2.2 (by simpa [interior_Ici] using hx)
  have heven : f (-r) = f r := symmetricCauchyMixturePDF_even α t r
  have hmin_Icc : ∀ x ∈ Icc (-r) r, x ≠ 0 → f 0 < f x := by
    intro x hx hx0
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · exact hanti1 ⟨hx.1, hlt.le⟩ ⟨by linarith, le_rfl⟩ hlt
    · exact absurd rfl hx0
    · exact hmono2 ⟨le_rfl, by linarith⟩ ⟨hgt.le, hx.2⟩ hgt
  have hloc : IsLocalMin f 0 := by
    filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr hr_pos) hr_pos] with x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · exact le_rfl
    · exact (hmin_Icc x hx hx0).le
  have hmax_le : ∀ x : ℝ, f x ≤ f r := by
    intro x
    rcases le_or_gt x (-r) with h1 | h1
    · exact heven ▸ hmono1.monotoneOn h1 (mem_Iic.mpr le_rfl) h1
    · rcases le_or_gt x 0 with h2 | h2
      · exact heven ▸ hanti1.antitoneOn ⟨le_rfl, by linarith⟩ ⟨h1.le, h2⟩ h1.le
      · rcases le_or_gt x r with h3 | h3
        · exact hmono2.monotoneOn ⟨h2.le, h3⟩ ⟨by linarith, le_rfl⟩ h3
        · exact hanti2.antitoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr h3.le) h3.le
  refine ⟨hmin_Icc, hloc, hmax_le, fun x => heven ▸ hmax_le x, fun x => ⟨fun heq => ?_, ?_⟩⟩
  · by_contra hne
    push Not at hne
    rcases lt_or_gt_of_ne hne.2 with h1 | h1
    · linarith [hmono1 (mem_Iic.mpr h1.le) (mem_Iic.mpr le_rfl) h1]
    · rcases le_or_gt x 0 with h2 | h2
      · linarith [hanti1 ⟨le_rfl, by linarith⟩ ⟨h1.le, h2⟩ h1]
      · rcases lt_or_gt_of_ne hne.1 with h3 | h3
        · linarith [hmono2 ⟨h2.le, h3.le⟩ ⟨by linarith, le_rfl⟩ h3]
        · linarith [hanti2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr h3.le) h3]
  · rintro (rfl | rfl)
    · rfl
    · exact heven

/-- Bimodality specialization for `α = 2`: the stationary points of `cauchyMixturePDF 2 (1 / 2) t`
are `0` and `± t * √(√2 - 1)`, and the latter are the two global maxima. -/
theorem symmetricCauchyMixture_two_bimodal {t : ℝ} (ht : 0 < t) :
    let r := t * Real.sqrt (Real.sqrt 2 - 1)
    (∀ x : ℝ, deriv (cauchyMixturePDF 2 (1 / 2) t) x = 0 ↔ x = 0 ∨ x = r ∨ x = -r) ∧
    (∀ x : ℝ, cauchyMixturePDF 2 (1 / 2) t x ≤ cauchyMixturePDF 2 (1 / 2) t r) ∧
    (∀ x : ℝ, cauchyMixturePDF 2 (1 / 2) t x = cauchyMixturePDF 2 (1 / 2) t r ↔
      x = r ∨ x = -r) := by
  have hsin : 2 * Real.sin (Real.pi / (2 * (2 : ℝ))) - 1 = Real.sqrt 2 - 1 := by
    have hpi4 : Real.pi / (2 * (2 : ℝ)) = Real.pi / 4 := by ring
    rw [hpi4, Real.sin_pi_div_four]
    ring
  have hstat := symmetricCauchyMixture_stationary_iff_of_lt_three one_lt_two (by norm_num) ht
  have hbi := symmetricCauchyMixture_bimodal one_lt_two (by norm_num) ht
  dsimp only at hbi
  rw [hsin] at hstat hbi
  exact ⟨hstat, hbi.2.2.1, hbi.2.2.2.2⟩

/-- **Unimodality of the symmetric Cauchy mixture (`3 ≤ α`)**: `x = 0` is the unique stationary
point, the density is strictly increasing on `(-∞, 0]` and strictly decreasing on `[0, ∞)`, and
`x = 0` is the unique global maximum. -/
theorem symmetricCauchyMixture_unimodal {α t : ℝ} (hα3 : 3 ≤ α) (ht : 0 < t) :
    (∀ x : ℝ, deriv (cauchyMixturePDF α (1 / 2) t) x = 0 ↔ x = 0) ∧
    StrictMonoOn (cauchyMixturePDF α (1 / 2) t) (Iic 0) ∧
    StrictAntiOn (cauchyMixturePDF α (1 / 2) t) (Ici 0) ∧
    (∀ x : ℝ, cauchyMixturePDF α (1 / 2) t x ≤ cauchyMixturePDF α (1 / 2) t 0) ∧
    (∀ x : ℝ, cauchyMixturePDF α (1 / 2) t x = cauchyMixturePDF α (1 / 2) t 0 ↔ x = 0) := by
  have hα1 : 1 < α := by linarith
  set f := cauchyMixturePDF α (1 / 2) t
  have hcont : Continuous f := (contDiff_cauchyMixturePDF hα1 ht (1 / 2) (n := 0)).continuous
  have h2b : 2 * Real.sin (Real.pi / (2 * α)) - 1 ≤ 0 := by
    linarith [sin_pi_div_two_mul_le_one_half hα3]
  have hsign : ∀ x : ℝ, (x < 0 → 0 < deriv f x) ∧ (0 < x → deriv f x < 0) := by
    intro x
    dsimp only [f]
    rw [deriv_symmetricCauchyMixturePDF hα1 ht x]
    have hpre : 0 < 2 * t * Real.cos (Real.pi / (2 * α)) / Real.pi :=
      div_pos (mul_pos (mul_pos zero_lt_two ht) (cos_pi_div_two_mul_pos hα1)) Real.pi_pos
    have hden : 0 < (x ^ 4 + t ^ 4 + 2 * x ^ 2 * t ^ 2 * Real.cos (Real.pi / α)) ^ 2 :=
      sq_pos_of_pos (cauchyMixtureDenom_pos hα1 ht x)
    have hmid : 0 < x ^ 2 + (2 * Real.sin (Real.pi / (2 * α)) + 1) * t ^ 2 := by
      have hsin := sin_pi_div_two_mul_pos hα1
      positivity
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · have hfac : 0 < x ^ 2 - (2 * Real.sin (Real.pi / (2 * α)) - 1) * t ^ 2 := by
        nlinarith [sq_pos_of_neg hx, sq_pos_of_pos ht]
      have hprod : x * (x ^ 2 + (2 * Real.sin (Real.pi / (2 * α)) + 1) * t ^ 2) *
          (x ^ 2 - (2 * Real.sin (Real.pi / (2 * α)) - 1) * t ^ 2) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hx hmid) hfac
      exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr hpre) (div_neg_of_neg_of_pos hprod hden)
    · have hfac : 0 < x ^ 2 - (2 * Real.sin (Real.pi / (2 * α)) - 1) * t ^ 2 := by
        nlinarith [sq_pos_of_pos hx, sq_pos_of_pos ht]
      have hprod : 0 < x * (x ^ 2 + (2 * Real.sin (Real.pi / (2 * α)) + 1) * t ^ 2) *
          (x ^ 2 - (2 * Real.sin (Real.pi / (2 * α)) - 1) * t ^ 2) :=
        mul_pos (mul_pos hx hmid) hfac
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hpre) (div_pos hprod hden)
  have hmono : StrictMonoOn f (Iic 0) :=
    strictMonoOn_of_deriv_pos (convex_Iic 0) hcont.continuousOn fun x hx =>
      (hsign x).1 (by simpa [interior_Iic] using hx)
  have hanti : StrictAntiOn f (Ici 0) :=
    strictAntiOn_of_deriv_neg (convex_Ici 0) hcont.continuousOn fun x hx =>
      (hsign x).2 (by simpa [interior_Ici] using hx)
  refine ⟨fun x => ⟨fun h0 => ?_, ?_⟩, hmono, hanti, fun x => ?_, fun x => ⟨fun heq => ?_, ?_⟩⟩
  · by_contra hx0
    rcases lt_or_gt_of_ne hx0 with hlt | hgt
    · exact ((hsign x).1 hlt).ne' h0
    · exact ((hsign x).2 hgt).ne h0
  · rintro rfl
    dsimp only [f]
    rw [deriv_symmetricCauchyMixturePDF hα1 ht 0]
    simp
  · rcases le_or_gt x 0 with hle | hgt
    · exact hmono.monotoneOn hle (mem_Iic.mpr le_rfl) hle
    · exact hanti.antitoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hgt.le) hgt.le
  · by_contra hx0
    rcases lt_or_gt_of_ne hx0 with hlt | hgt
    · exact (hmono (mem_Iic.mpr hlt.le) (mem_Iic.mpr le_rfl) hlt).ne heq
    · exact (hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hgt.le) hgt).ne heq
  · rintro rfl
    rfl

/-! ### Asymmetric Cauchy Mixture and Inflection Point Analysis -/

/-- For `1 < α < 2`, `cos (π / α) < 0`. -/
theorem cos_pi_div_neg_of_lt_two {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    Real.cos (Real.pi / α) < 0 := by
  apply Real.cos_neg_of_pi_div_two_lt_of_lt
  · exact div_lt_div_of_pos_left Real.pi_pos (by linarith) (by linarith)
  · have h1 : Real.pi / α < Real.pi := div_lt_self Real.pi_pos hα1
    linarith [Real.pi_pos]

/-- For `1 < α`, `√(-cos (π / α)) < sin (π / (2 * α))`. -/
theorem sqrt_neg_cos_pi_div_lt_sin {α : ℝ} (hα1 : 1 < α) :
    Real.sqrt (-Real.cos (Real.pi / α)) < Real.sin (Real.pi / (2 * α)) := by
  have hsin_pos := sin_pi_div_two_mul_pos hα1
  have hsin_lt := sin_pi_div_two_mul_lt_one hα1
  rw [Real.sqrt_lt' hsin_pos, cos_pi_div_eq_one_sub_two_sq_sin]
  nlinarith

/-- Mixing weight `p` aligning the linear and quadratic stationary factors of the asymmetric
Cauchy mixture density at `x₀ = s * t * √(-cos (π / α))` (`s = ±1`). -/
noncomputable def asymmetricInflectionWeight (α s : ℝ) : ℝ :=
  (Real.sin (Real.pi / (2 * α)) - s * Real.sqrt (-Real.cos (Real.pi / α))) /
    (2 * Real.sin (Real.pi / (2 * α)))

/-- For `1 < α` and `s ∈ {1, -1}`, `asymmetricInflectionWeight α s ∈ (0, 1)`. -/
theorem asymmetricInflectionWeight_mem_Ioo {α : ℝ} (hα1 : 1 < α)
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    asymmetricInflectionWeight α s ∈ Ioo (0 : ℝ) 1 := by
  have hsin := sin_pi_div_two_mul_pos hα1
  have hlt := sqrt_neg_cos_pi_div_lt_sin hα1
  have hsq_nn : 0 ≤ Real.sqrt (-Real.cos (Real.pi / α)) := Real.sqrt_nonneg _
  rw [asymmetricInflectionWeight, mem_Ioo, lt_div_iff₀ (by positivity),
    div_lt_one (by positivity)]
  rcases hs with rfl | rfl <;> constructor <;> linarith

/-- Key alignment relation `-(2 * p - 1) * t * sin (π / (2 * α)) = s * t * √(-cos (π / α))`
for `p = asymmetricInflectionWeight α s`. -/
theorem asymmetricInflectionWeight_rootrel {α : ℝ} (hα1 : 1 < α) (t s : ℝ) :
    -(2 * asymmetricInflectionWeight α s - 1) * t * Real.sin (Real.pi / (2 * α)) =
      s * t * Real.sqrt (-Real.cos (Real.pi / α)) := by
  have hsin : Real.sin (Real.pi / (2 * α)) ≠ 0 := (sin_pi_div_two_mul_pos hα1).ne'
  rw [asymmetricInflectionWeight]
  field_simp [hsin]
  ring

/-- For `1 < α < 2` and `s ∈ {1, -1}`, `x₀ = s * t * √(-cos (π / α))` is a stationary point of
the asymmetric Cauchy mixture density with weight `asymmetricInflectionWeight α s`. -/
theorem deriv_cauchyMixturePDF_asymmetricInflection_eq_zero {α t : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (ht : 0 < t) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    deriv (cauchyMixturePDF α (asymmetricInflectionWeight α s) t)
      (s * t * Real.sqrt (-Real.cos (Real.pi / α))) = 0 := by
  set x₀ := s * t * Real.sqrt (-Real.cos (Real.pi / α))
  rw [deriv_cauchyMixturePDF hα1 ht (asymmetricInflectionWeight α s) x₀]
  have hrel : x₀ + (2 * asymmetricInflectionWeight α s - 1) * t *
      Real.sin (Real.pi / (2 * α)) = 0 := by
    have h := asymmetricInflectionWeight_rootrel hα1 t s
    dsimp only [x₀]
    linarith
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hquad : x₀ ^ 2 + t ^ 2 * Real.cos (Real.pi / α) = 0 := by
    dsimp only [x₀]
    rw [mul_pow, mul_pow, hs2, one_mul,
      Real.sq_sqrt (neg_nonneg.mpr (cos_pi_div_neg_of_lt_two hα1 hα2).le)]
    ring
  rw [hrel, hquad]
  ring

/-- Second derivative of the asymmetric Cauchy mixture density at the stationary point
`x₀ = s * t * √(-cos (π / α))` for `1 < α < 2` and `s ∈ {1, -1}`. -/
theorem iteratedDeriv_two_cauchyMixturePDF_asymmetricInflection {α t : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (ht : 0 < t) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    iteratedDeriv 2 (cauchyMixturePDF α (asymmetricInflectionWeight α s) t)
      (s * t * Real.sqrt (-Real.cos (Real.pi / α))) =
      (1 / Real.pi) * ((3 * Real.cos (Real.pi / (2 * α)) ^ 2 - 1) /
        (2 * t ^ 3 * Real.cos (Real.pi / (2 * α)) * Real.sin (Real.pi / (2 * α)) ^ 4)) := by
  set p := asymmetricInflectionWeight α s
  set x₀ := s * t * Real.sqrt (-Real.cos (Real.pi / α))
  set a := Real.cos (Real.pi / (2 * α))
  set b := Real.sin (Real.pi / (2 * α))
  set c := Real.cos (Real.pi / α)
  set m := (2 * p - 1) * t * b
  let P : ℝ → ℝ := fun x =>
    (x + m) * (x ^ 4 + t ^ 4 + 2 * x ^ 2 * t ^ 2 * c) -
      2 * x * (x ^ 2 + t ^ 2 + 2 * x * m) * (x ^ 2 + t ^ 2 * c)
  let Q : ℝ → ℝ := fun x => x ^ 4 + t ^ 4 + 2 * x ^ 2 * t ^ 2 * c
  have hderiv_eq : deriv (cauchyMixturePDF α p t) = fun x =>
      (2 * t * a / Real.pi) * (P x / Q x ^ 2) := by
    ext x
    rw [deriv_cauchyMixturePDF hα1 ht p x]
    dsimp only [P, Q, a, b, c, m]
    ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_eq]
  have hm_eq : m = -x₀ := by
    have h := asymmetricInflectionWeight_rootrel hα1 t s
    dsimp only [m, x₀, p, b]
    linarith
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hx₀2 : x₀ ^ 2 = -c * t ^ 2 := by
    dsimp only [x₀, c]
    rw [mul_pow, mul_pow, hs2, one_mul,
      Real.sq_sqrt (neg_nonneg.mpr (cos_pi_div_neg_of_lt_two hα1 hα2).le)]
    ring
  have hx₀2_sub : x₀ ^ 2 + t ^ 2 * c = 0 := by linarith
  have hP0 : P x₀ = 0 := by
    dsimp only [P, Q]
    rw [hm_eq, hx₀2_sub]
    ring
  have hP' : HasDerivAt P (Q x₀ - 4 * x₀ ^ 2 * (t ^ 2 - x₀ ^ 2)) x₀ := by
    have hd1 : HasDerivAt (fun x : ℝ => (x + m) * Q x)
        (1 * Q x₀ + (x₀ + m) * (4 * x₀ * (x₀ ^ 2 + t ^ 2 * c))) x₀ :=
      ((hasDerivAt_id' x₀).add_const m).mul (hasDerivAt_cauchyMixtureDenom c t x₀)
    have hd2 : HasDerivAt (fun x : ℝ => 2 * x * (x ^ 2 + t ^ 2 + 2 * x * m))
        (2 * (x₀ ^ 2 + t ^ 2 + 2 * x₀ * m) + 2 * x₀ * (2 * (x₀ + m))) x₀ := by
      have hlin : HasDerivAt (fun x : ℝ => x ^ 2 + t ^ 2 + 2 * x * m) (2 * (x₀ + m)) x₀ := by
        convert hasDerivAt_cauchyMixtureNum m t x₀ using 2
        ring
      convert ((hasDerivAt_id' x₀).const_mul 2).mul hlin using 1
      ring
    have hd3 : HasDerivAt (fun x : ℝ => x ^ 2 + t ^ 2 * c) (2 * x₀) x₀ := by
      simpa using (hasDerivAt_pow 2 x₀).add_const (t ^ 2 * c)
    convert hd1.sub (hd2.mul hd3) using 1
    rw [hm_eq, hx₀2_sub]
    ring
  have hQ2' : HasDerivAt (fun x => Q x ^ 2)
      (2 * Q x₀ * (4 * x₀ * (x₀ ^ 2 + t ^ 2 * c))) x₀ := by
    convert (hasDerivAt_cauchyMixtureDenom c t x₀).pow 2 using 1
    ring
  have hQ_pos : 0 < Q x₀ := cauchyMixtureDenom_pos hα1 ht x₀
  have htot : HasDerivAt (fun x => (2 * t * a / Real.pi) * (P x / Q x ^ 2))
      ((2 * t * a / Real.pi) * (((Q x₀ - 4 * x₀ ^ 2 * (t ^ 2 - x₀ ^ 2)) * Q x₀ ^ 2 -
        P x₀ * (2 * Q x₀ * (4 * x₀ * (x₀ ^ 2 + t ^ 2 * c)))) / (Q x₀ ^ 2) ^ 2)) x₀ :=
    (hP'.div hQ2' (pow_ne_zero 2 hQ_pos.ne')).const_mul (2 * t * a / Real.pi)
  rw [htot.deriv, hP0, zero_mul, sub_zero]
  have hc_a : c = 2 * a ^ 2 - 1 := cos_pi_div_eq_two_sq_cos_sub_one α
  have hab : a ^ 2 + b ^ 2 = 1 := Real.cos_sq_add_sin_sq (Real.pi / (2 * α))
  have hQ_val : Q x₀ = 4 * a ^ 2 * b ^ 2 * t ^ 4 := by
    dsimp only [Q]
    calc
      x₀ ^ 4 + t ^ 4 + 2 * x₀ ^ 2 * t ^ 2 * c
          = (x₀ ^ 2) ^ 2 + t ^ 4 + 2 * (x₀ ^ 2) * t ^ 2 * c := by ring
      _ = (-c * t ^ 2) ^ 2 + t ^ 4 + 2 * (-c * t ^ 2) * t ^ 2 * c := by rw [hx₀2]
      _ = (1 - (2 * a ^ 2 - 1) ^ 2) * t ^ 4 := by rw [hc_a]; ring
      _ = 4 * a ^ 2 * b ^ 2 * t ^ 4 := by
          have hb2 : b ^ 2 = 1 - a ^ 2 := by linarith
          rw [hb2]; ring
  have hP'_val : Q x₀ - 4 * x₀ ^ 2 * (t ^ 2 - x₀ ^ 2) = 4 * a ^ 2 * (3 * a ^ 2 - 1) * t ^ 4 := by
    rw [hQ_val, hx₀2, hc_a]
    have hb2 : b ^ 2 = 1 - a ^ 2 := by linarith
    rw [hb2]; ring
  rw [hP'_val, hQ_val]
  have ha_ne : a ≠ 0 := (cos_pi_div_two_mul_pos hα1).ne'
  have hb_ne : b ≠ 0 := (sin_pi_div_two_mul_pos hα1).ne'
  have ht_ne : t ≠ 0 := ht.ne'
  field_simp [Real.pi_ne_zero, ha_ne, hb_ne, ht_ne]
  ring

/-- Critical order `α* = π / (2 * arccos (1 / √3))` at which the second derivative of the
asymmetric Cauchy mixture vanishes at the stationary point. -/
noncomputable def criticalInflectionAlpha : ℝ :=
  Real.pi / (2 * Real.arccos (1 / Real.sqrt 3))

/-- The critical order `criticalInflectionAlpha` lies strictly in `(1, 2)`. -/
theorem criticalInflectionAlpha_mem_Ioo :
    criticalInflectionAlpha ∈ Ioo (1 : ℝ) 2 := by
  have h3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hinv_pos : 0 < 1 / Real.sqrt 3 := div_pos zero_lt_one h3_pos
  have hlt_sqrt2 : 1 / Real.sqrt 3 < Real.sqrt 2 / 2 := by
    have h1 : (1 / Real.sqrt 3) ^ 2 < (Real.sqrt 2 / 2) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num), div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith
  have harc_pi4 : Real.arccos (Real.sqrt 2 / 2) = Real.pi / 4 := by
    rw [← Real.cos_pi_div_four]
    exact Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have h2_le : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have harc_lo : Real.pi / 4 < Real.arccos (1 / Real.sqrt 3) := by
    rw [← harc_pi4]
    exact Real.arccos_lt_arccos (by linarith) hlt_sqrt2 (by linarith)
  have harc_hi : Real.arccos (1 / Real.sqrt 3) < Real.pi / 2 := by
    rw [← Real.arccos_zero]
    refine Real.arccos_lt_arccos (by norm_num) hinv_pos ?_
    have h1 : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    exact (div_le_one h3_pos).mpr h1
  rw [criticalInflectionAlpha, mem_Ioo, one_lt_div (by linarith [Real.pi_pos]),
    div_lt_iff₀ (by linarith [Real.pi_pos])]
  exact ⟨by linarith, by linarith⟩

private lemma pi_div_two_mul_criticalInflectionAlpha :
    Real.pi / (2 * criticalInflectionAlpha) = Real.arccos (1 / Real.sqrt 3) := by
  have hpos : 0 < criticalInflectionAlpha := zero_lt_one.trans criticalInflectionAlpha_mem_Ioo.1
  rw [criticalInflectionAlpha]
  field_simp [Real.pi_ne_zero, hpos.ne']

private lemma cos_pi_div_two_mul_criticalInflectionAlpha :
    Real.cos (Real.pi / (2 * criticalInflectionAlpha)) = 1 / Real.sqrt 3 := by
  have h3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [pi_div_two_mul_criticalInflectionAlpha, Real.cos_arccos]
  · linarith [div_pos zero_lt_one h3_pos]
  · have h1 : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    exact (div_le_one h3_pos).mpr h1

private lemma sin_pi_div_two_mul_criticalInflectionAlpha :
    Real.sin (Real.pi / (2 * criticalInflectionAlpha)) = Real.sqrt 2 / Real.sqrt 3 := by
  rw [pi_div_two_mul_criticalInflectionAlpha, Real.sin_arccos]
  have h1 : 1 - (1 / Real.sqrt 3) ^ 2 = 2 / 3 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [h1, Real.sqrt_div (by norm_num)]

private lemma cos_pi_div_criticalInflectionAlpha :
    Real.cos (Real.pi / criticalInflectionAlpha) = -(1 / 3) := by
  rw [cos_pi_div_eq_two_sq_cos_sub_one, cos_pi_div_two_mul_criticalInflectionAlpha,
    div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- At `α = criticalInflectionAlpha`, the mixing weight simplifies to `(√2 - s) / (2 * √2)`. -/
theorem asymmetricInflectionWeight_criticalInflectionAlpha {s : ℝ} :
    asymmetricInflectionWeight criticalInflectionAlpha s =
      (Real.sqrt 2 - s) / (2 * Real.sqrt 2) := by
  rw [asymmetricInflectionWeight, sin_pi_div_two_mul_criticalInflectionAlpha,
    cos_pi_div_criticalInflectionAlpha, neg_neg, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [h2, h3]

/-- At `α = criticalInflectionAlpha`, the stationary point simplifies to `s * (t / √3)`. -/
theorem criticalInflectionPoint_eq (t s : ℝ) :
    s * t * Real.sqrt (-Real.cos (Real.pi / criticalInflectionAlpha)) = s * (t / Real.sqrt 3) := by
  rw [cos_pi_div_criticalInflectionAlpha, neg_neg, Real.sqrt_div zero_le_one, Real.sqrt_one]
  ring

/-- Factored first derivative of the asymmetric Cauchy mixture density at the critical
parameter pair `(criticalInflectionAlpha, asymmetricInflectionWeight criticalInflectionAlpha s)`. -/
theorem deriv_cauchyMixturePDF_critical {t : ℝ} (ht : 0 < t) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (x : ℝ) :
    deriv (cauchyMixturePDF criticalInflectionAlpha
      (asymmetricInflectionWeight criticalInflectionAlpha s) t) x =
      -(2 * t / (Real.pi * Real.sqrt 3)) *
        (((x - s * (t / Real.sqrt 3)) ^ 2 *
            (x ^ 3 - s * (t / Real.sqrt 3) * x ^ 2 + t ^ 2 * x + s * Real.sqrt 3 * t ^ 3)) /
          (x ^ 4 + t ^ 4 - 2 * t ^ 2 / 3 * x ^ 2) ^ 2) := by
  have hα := criticalInflectionAlpha_mem_Ioo
  rw [deriv_cauchyMixturePDF hα.1 ht _ x,
    asymmetricInflectionWeight_criticalInflectionAlpha,
    cos_pi_div_two_mul_criticalInflectionAlpha,
    sin_pi_div_two_mul_criticalInflectionAlpha,
    cos_pi_div_criticalInflectionAlpha]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hden1 : x ^ 4 + t ^ 4 + 2 * x ^ 2 * t ^ 2 * -(1 / 3) ≠ 0 := by
    rw [← cos_pi_div_criticalInflectionAlpha]
    exact (cauchyMixtureDenom_pos hα.1 ht x).ne'
  set r3 := Real.sqrt 3
  have hr3_sq : r3 ^ 2 = 3 := hsq3
  have hr3_ne : r3 ≠ 0 := h3
  have hden_eq : x ^ 4 + t ^ 4 + 2 * x ^ 2 * t ^ 2 * -(1 / 3) =
      x ^ 4 + t ^ 4 - 2 * t ^ 2 / 3 * x ^ 2 := by ring
  rw [hden_eq]
  have hnum : (2 * t * (1 / r3) / Real.pi) *
      ((x + (2 * ((Real.sqrt 2 - s) / (2 * Real.sqrt 2)) - 1) * t * (Real.sqrt 2 / r3)) *
          (x ^ 4 + t ^ 4 - 2 * t ^ 2 / 3 * x ^ 2) -
        2 * x * (x ^ 2 + t ^ 2 +
            2 * x * t * (2 * ((Real.sqrt 2 - s) / (2 * Real.sqrt 2)) - 1) * (Real.sqrt 2 / r3)) *
          (x ^ 2 + t ^ 2 * -(1 / 3))) =
      -(2 * t / (Real.pi * r3)) *
        ((x - s * (t / r3)) ^ 2 * (x ^ 3 - s * (t / r3) * x ^ 2 + t ^ 2 * x + s * r3 * t ^ 3)) := by
    have hr3_cube : r3 ^ 3 = 3 * r3 := by
      calc r3 ^ 3 = r3 ^ 2 * r3 := by ring
        _ = 3 * r3 := by rw [hr3_sq]
    have hr3_pow4 : r3 ^ 4 = 9 := by
      calc r3 ^ 4 = (r3 ^ 2) ^ 2 := by ring
        _ = 9 := by rw [hr3_sq]; norm_num
    rcases hs with rfl | rfl <;>
      field_simp [Real.pi_ne_zero, h2, hr3_ne] <;>
      ring_nf <;>
      simp only [hr3_sq, hr3_cube, hr3_pow4] <;>
      ring
  calc
    (2 * t * (1 / r3) / Real.pi) *
        (((x + (2 * ((Real.sqrt 2 - s) / (2 * Real.sqrt 2)) - 1) * t * (Real.sqrt 2 / r3)) *
            (x ^ 4 + t ^ 4 - 2 * t ^ 2 / 3 * x ^ 2) -
          2 * x * (x ^ 2 + t ^ 2 + 2 * x * t * (2 * ((Real.sqrt 2 - s) / (2 * Real.sqrt 2)) - 1) *
              (Real.sqrt 2 / r3)) * (x ^ 2 + t ^ 2 * -(1 / 3))) /
          (x ^ 4 + t ^ 4 - 2 * t ^ 2 / 3 * x ^ 2) ^ 2)
      = ((2 * t * (1 / r3) / Real.pi) *
          ((x + (2 * ((Real.sqrt 2 - s) / (2 * Real.sqrt 2)) - 1) * t * (Real.sqrt 2 / r3)) *
              (x ^ 4 + t ^ 4 - 2 * t ^ 2 / 3 * x ^ 2) -
            2 * x * (x ^ 2 + t ^ 2 + 2 * x * t * (2 * ((Real.sqrt 2 - s) / (2 * Real.sqrt 2)) - 1) *
                (Real.sqrt 2 / r3)) * (x ^ 2 + t ^ 2 * -(1 / 3)))) /
          (x ^ 4 + t ^ 4 - 2 * t ^ 2 / 3 * x ^ 2) ^ 2 := by ring
    _ = (-(2 * t / (Real.pi * r3)) *
          ((x - s * (t / r3)) ^ 2 * (x ^ 3 - s * (t / r3) * x ^ 2 + t ^ 2 * x + s * r3 * t ^ 3))) /
          (x ^ 4 + t ^ 4 - 2 * t ^ 2 / 3 * x ^ 2) ^ 2 := by rw [hnum]
    _ = -(2 * t / (Real.pi * r3)) *
          (((x - s * (t / r3)) ^ 2 * (x ^ 3 - s * (t / r3) * x ^ 2 + t ^ 2 * x + s * r3 * t ^ 3)) /
            (x ^ 4 + t ^ 4 - 2 * t ^ 2 / 3 * x ^ 2) ^ 2) := by ring

/-- The cubic factor `x ↦ x ^ 3 - s * (t / √3) * x ^ 2 + t ^ 2 * x + s * √3 * t ^ 3` has
strictly positive derivative everywhere and is therefore strictly increasing on `ℝ`. -/
theorem criticalInflectionCubic_strictMono {t : ℝ} (ht : 0 < t) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    (∀ x : ℝ, 0 < deriv (fun y : ℝ =>
      y ^ 3 - s * (t / Real.sqrt 3) * y ^ 2 + t ^ 2 * y + s * Real.sqrt 3 * t ^ 3) x) ∧
    StrictMono (fun y : ℝ =>
      y ^ 3 - s * (t / Real.sqrt 3) * y ^ 2 + t ^ 2 * y + s * Real.sqrt 3 * t ^ 3) := by
  let C : ℝ → ℝ := fun y =>
    y ^ 3 - s * (t / Real.sqrt 3) * y ^ 2 + t ^ 2 * y + s * Real.sqrt 3 * t ^ 3
  have hderiv : ∀ x : ℝ, deriv C x = 3 * x ^ 2 - 2 * s * (t / Real.sqrt 3) * x + t ^ 2 := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
    have h2 : HasDerivAt (fun y : ℝ => s * (t / Real.sqrt 3) * y ^ 2)
        (2 * s * (t / Real.sqrt 3) * x) x := by
      convert (hasDerivAt_pow 2 x).const_mul (s * (t / Real.sqrt 3)) using 1
      ring
    have h3 : HasDerivAt (fun y : ℝ => t ^ 2 * y + s * Real.sqrt 3 * t ^ 3) (t ^ 2) x := by
      simpa using ((hasDerivAt_id' x).const_mul (t ^ 2)).add_const (s * Real.sqrt 3 * t ^ 3)
    have hsum : HasDerivAt C (3 * x ^ 2 - 2 * s * (t / Real.sqrt 3) * x + t ^ 2) x := by
      refine ((h1.sub h2).add h3).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
      dsimp [C]
      ring
    exact hsum.deriv
  have hpos : ∀ x : ℝ, 0 < deriv C x := by
    intro x
    rw [hderiv x]
    set r3 := Real.sqrt 3
    have hr3_sq : r3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hr3_ne : r3 ≠ 0 := by positivity
    have hid : 3 * x ^ 2 - 2 * s * (t / r3) * x + t ^ 2 =
        (3 * x - s * (t / r3)) ^ 2 / 3 + 8 * t ^ 2 / 9 := by
      rcases hs with rfl | rfl <;>
        field_simp [hr3_ne] <;>
        ring_nf <;>
        simp only [hr3_sq] <;>
        ring
    rw [hid]
    positivity
  exact ⟨hpos, strictMono_of_deriv_pos hpos⟩

private lemma strictMonoOn_Iic_punctured {f : ℝ → ℝ} (hf : Continuous f) (x₀ b : ℝ)
    (hpos : ∀ x < b, x ≠ x₀ → 0 < deriv f x) :
    StrictMonoOn f (Iic b) := by
  by_cases hx0 : x₀ < b
  · have h1 : StrictMonoOn f (Iic x₀) := by
      refine strictMonoOn_of_deriv_pos (convex_Iic x₀) hf.continuousOn fun x hx => ?_
      rw [interior_Iic] at hx
      exact hpos x (lt_trans hx hx0) hx.ne
    have h2 : StrictMonoOn f (Icc x₀ b) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc x₀ b) hf.continuousOn fun x hx => ?_
      rw [interior_Icc] at hx
      exact hpos x hx.2 hx.1.ne'
    intro x hx y hy hxy
    rcases le_or_gt y x₀ with hy0 | hy0
    · exact h1 (le_trans hxy.le hy0) hy0 hxy
    · rcases lt_or_ge x x₀ with hx_lt | hx_ge
      · exact lt_trans (h1 hx_lt.le le_rfl hx_lt) (h2 ⟨le_rfl, hx0.le⟩ ⟨hy0.le, hy⟩ hy0)
      · exact h2 ⟨hx_ge, hx⟩ ⟨hy0.le, hy⟩ hxy
  · refine strictMonoOn_of_deriv_pos (convex_Iic b) hf.continuousOn fun x hx => ?_
    rw [interior_Iic] at hx
    exact hpos x hx fun h => hx0 (h ▸ hx)

private lemma strictAntiOn_Ici_punctured {f : ℝ → ℝ} (hf : Continuous f) (a x₀ : ℝ)
    (hneg : ∀ x > a, x ≠ x₀ → deriv f x < 0) :
    StrictAntiOn f (Ici a) := by
  by_cases hx0 : a < x₀
  · have h1 : StrictAntiOn f (Icc a x₀) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc a x₀) hf.continuousOn fun x hx => ?_
      rw [interior_Icc] at hx
      exact hneg x hx.1 hx.2.ne
    have h2 : StrictAntiOn f (Ici x₀) := by
      refine strictAntiOn_of_deriv_neg (convex_Ici x₀) hf.continuousOn fun x hx => ?_
      rw [interior_Ici] at hx
      exact hneg x (lt_trans hx0 hx) hx.ne'
    intro x hx y hy hxy
    rcases le_or_gt y x₀ with hy0 | hy0
    · exact h1 ⟨hx, le_trans hxy.le hy0⟩ ⟨hy, hy0⟩ hxy
    · rcases lt_or_ge x x₀ with hx_lt | hx_ge
      · exact lt_trans (h2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy0.le) hy0)
          (h1 ⟨hx, hx_lt.le⟩ ⟨hx0.le, le_rfl⟩ hx_lt)
      · exact h2 (mem_Ici.mpr hx_ge) (mem_Ici.mpr hy0.le) hxy
  · refine strictAntiOn_of_deriv_neg (convex_Ici a) hf.continuousOn fun x hx => ?_
    rw [interior_Ici] at hx
    exact hneg x hx fun h => hx0 (h ▸ hx)

/-- **Existence of a stationary inflection point and unique global maximum**: at the critical
order `criticalInflectionAlpha` and weight `asymmetricInflectionWeight criticalInflectionAlpha s`
(`s ∈ {1, -1}`), `x₀ = s * (t / √3)` is a stationary inflection point (`deriv = 0`,
`iteratedDeriv 2 = 0`, `iteratedDeriv 3 ≠ 0`, constant derivative sign across `x₀`, neither a
local minimum nor a local maximum), and the density has a unique global maximum `x_max` which
together with `x₀` forms its exact set of two stationary points. -/
theorem asymmetricCauchyMixture_critical_inflection_and_mode {t : ℝ} (ht : 0 < t)
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    let f := cauchyMixturePDF criticalInflectionAlpha
      (asymmetricInflectionWeight criticalInflectionAlpha s) t
    let x₀ := s * (t / Real.sqrt 3)
    deriv f x₀ = 0 ∧
    iteratedDeriv 2 f x₀ = 0 ∧
    iteratedDeriv 3 f x₀ ≠ 0 ∧
    (∀ᶠ x in nhds x₀, s * deriv f x ≤ 0) ∧
    ¬ IsLocalMin f x₀ ∧
    ¬ IsLocalMax f x₀ ∧
    ∃! x_max : ℝ,
      (∀ x : ℝ, f x ≤ f x_max) ∧
      (∀ x : ℝ, f x = f x_max ↔ x = x_max) ∧
      (∀ x : ℝ, deriv f x = 0 ↔ x = x₀ ∨ x = x_max) := by
  intro f x₀
  have hα := criticalInflectionAlpha_mem_Ioo
  let C : ℝ → ℝ := fun x =>
    x ^ 3 - s * (t / Real.sqrt 3) * x ^ 2 + t ^ 2 * x + s * Real.sqrt 3 * t ^ 3
  let Q : ℝ → ℝ := fun x => x ^ 4 + t ^ 4 - 2 * t ^ 2 / 3 * x ^ 2
  have hQ_eq : ∀ x, Q x =
      x ^ 4 + t ^ 4 + 2 * x ^ 2 * t ^ 2 * Real.cos (Real.pi / criticalInflectionAlpha) := by
    intro x
    dsimp only [Q]
    rw [cos_pi_div_criticalInflectionAlpha]
    ring
  have hQ_pos : ∀ x, 0 < Q x := fun x => (hQ_eq x) ▸ cauchyMixtureDenom_pos hα.1 ht x
  have hpre_pos : 0 < 2 * t / (Real.pi * Real.sqrt 3) := by positivity
  have hcont_f : Continuous f := (contDiff_cauchyMixturePDF hα.1 ht _ (n := 0)).continuous
  have hdf_diff : ∀ x : ℝ, DifferentiableAt ℝ f x :=
    (contDiff_cauchyMixturePDF hα.1 ht _ (n := 1)).differentiable one_ne_zero
  have hd1 : deriv f x₀ = 0 := by
    dsimp only [f, x₀]
    rw [deriv_cauchyMixturePDF_critical ht hs]
    simp
  have hd2 : iteratedDeriv 2 f x₀ = 0 := by
    have h2 := iteratedDeriv_two_cauchyMixturePDF_asymmetricInflection hα.1 hα.2 ht hs
    rw [criticalInflectionPoint_eq t s, cos_pi_div_two_mul_criticalInflectionAlpha,
      div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h2
    norm_num at h2
    exact h2
  let g : ℝ → ℝ := fun x => -(2 * t / (Real.pi * Real.sqrt 3)) * (C x / Q x ^ 2)
  have hg_smooth : ContDiff ℝ 2 g := by
    dsimp only [g, C, Q]
    have hdiv : ContDiff ℝ 2 (fun x =>
        (x ^ 3 - s * (t / Real.sqrt 3) * x ^ 2 + t ^ 2 * x + s * Real.sqrt 3 * t ^ 3) /
          (x ^ 4 + t ^ 4 - 2 * t ^ 2 / 3 * x ^ 2) ^ 2) :=
      ContDiff.div (by fun_prop) (by fun_prop) fun x => pow_ne_zero 2 (hQ_pos x).ne'
    exact ContDiff.mul contDiff_const hdiv
  have hg_diff : Differentiable ℝ g := hg_smooth.differentiable (by norm_num)
  have hdg_diff : Differentiable ℝ (deriv g) := hg_smooth.differentiable_deriv_two
  have hderiv_f : deriv f = fun x => (x - x₀) ^ 2 * g x := by
    ext x
    dsimp only [f, g, C, Q, x₀]
    rw [deriv_cauchyMixturePDF_critical ht hs x]
    ring
  have hderiv2_f : iteratedDeriv 2 f = fun x => 2 * (x - x₀) * g x + (x - x₀) ^ 2 * deriv g x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_f]
    ext x
    have hsq : HasDerivAt (fun y : ℝ => (y - x₀) ^ 2) (2 * (x - x₀)) x := by
      convert ((hasDerivAt_id' x).sub_const x₀).pow 2 using 1
      ring
    exact (hsq.mul (hg_diff x).hasDerivAt).deriv
  have hd3_val : iteratedDeriv 3 f x₀ = 2 * g x₀ := by
    rw [iteratedDeriv_succ, hderiv2_f]
    have h1 : HasDerivAt (fun y : ℝ => 2 * (y - x₀) * g y)
        (2 * g x₀ + 2 * (x₀ - x₀) * deriv g x₀) x₀ := by
      have hlin : HasDerivAt (fun y : ℝ => 2 * (y - x₀)) 2 x₀ := by
        simpa using ((hasDerivAt_id' x₀).sub_const x₀).const_mul 2
      exact hlin.mul (hg_diff x₀).hasDerivAt
    have h2 : HasDerivAt (fun y : ℝ => (y - x₀) ^ 2 * deriv g y)
        (2 * (x₀ - x₀) * deriv g x₀ + (x₀ - x₀) ^ 2 * deriv (deriv g) x₀) x₀ := by
      have hsq : HasDerivAt (fun y : ℝ => (y - x₀) ^ 2) (2 * (x₀ - x₀)) x₀ := by
        convert ((hasDerivAt_id' x₀).sub_const x₀).pow 2 using 1
        ring
      exact hsq.mul (hdg_diff x₀).hasDerivAt
    have hsum : HasDerivAt (fun y : ℝ => 2 * (y - x₀) * g y + (y - x₀) ^ 2 * deriv g y)
        ((2 * g x₀ + 2 * (x₀ - x₀) * deriv g x₀) +
          (2 * (x₀ - x₀) * deriv g x₀ + (x₀ - x₀) ^ 2 * deriv (deriv g) x₀)) x₀ := h1.add h2
    rw [hsum.deriv]
    ring
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hCx₀ : C x₀ = 4 * s * t ^ 3 / Real.sqrt 3 := by
    dsimp only [C, x₀]
    field_simp [h3]
    rcases hs with rfl | rfl <;> nlinarith [hsq3]
  have hd3 : iteratedDeriv 3 f x₀ ≠ 0 := by
    rw [hd3_val]
    dsimp only [g]
    rw [hCx₀]
    have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    have hQ0 : Q x₀ ≠ 0 := (hQ_pos x₀).ne'
    have ht_ne : t ≠ 0 := ht.ne'
    simp [hs_ne, h3, ht_ne, hQ0, Real.pi_ne_zero]
  have hsCx₀ : 0 < s * C x₀ := by
    rw [hCx₀]
    calc
      0 < 4 * t ^ 3 / Real.sqrt 3 := by positivity
      _ = s ^ 2 * (4 * t ^ 3 / Real.sqrt 3) := by rw [hs2, one_mul]
      _ = s * (4 * s * t ^ 3 / Real.sqrt 3) := by ring
  have hcont_C : Continuous C := by
    dsimp only [C]
    fun_prop
  have hsC_nhds : ∀ᶠ x in nhds x₀, 0 < s * C x :=
    (continuous_const.mul hcont_C).continuousAt.eventually (lt_mem_nhds hsCx₀)
  have hsign_nhds : ∀ᶠ x in nhds x₀, s * deriv f x ≤ 0 := by
    filter_upwards [hsC_nhds] with x hx
    rw [hderiv_f]
    dsimp only [g]
    have hrew : s * ((x - x₀) ^ 2 * (-(2 * t / (Real.pi * Real.sqrt 3)) * (C x / Q x ^ 2))) =
        -((2 * t / (Real.pi * Real.sqrt 3)) * ((x - x₀) ^ 2 * (s * C x) / Q x ^ 2)) := by ring
    rw [hrew, neg_nonpos]
    exact mul_nonneg hpre_pos.le (div_nonneg (mul_nonneg (sq_nonneg _) hx.le) (sq_nonneg _))
  have hstrict_nhds : ∀ᶠ x in nhds x₀, x ≠ x₀ → s * deriv f x < 0 := by
    filter_upwards [hsC_nhds] with x hx hxne
    rw [hderiv_f]
    dsimp only [g]
    have hrew : s * ((x - x₀) ^ 2 * (-(2 * t / (Real.pi * Real.sqrt 3)) * (C x / Q x ^ 2))) =
        -((2 * t / (Real.pi * Real.sqrt 3)) * ((x - x₀) ^ 2 * (s * C x) / Q x ^ 2)) := by ring
    rw [hrew, neg_lt_zero]
    exact mul_pos hpre_pos
      (div_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hxne)) hx) (sq_pos_of_pos (hQ_pos x)))
  have hno_ext : ¬ IsLocalMin f x₀ ∧ ¬ IsLocalMax f x₀ := by
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hstrict_nhds
    have hanti_L : StrictAntiOn (fun y => s * f y) (Icc (x₀ - δ) x₀) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_const.mul hcont_f).continuousOn
        fun x hx => ?_
      have hx' : x ∈ Ioo (x₀ - δ) x₀ := by simpa [interior_Icc] using hx
      rw [((hdf_diff x).hasDerivAt.const_mul s).deriv]
      exact hδ (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩)
        hx'.2.ne
    have hanti_R : StrictAntiOn (fun y => s * f y) (Icc x₀ (x₀ + δ)) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_const.mul hcont_f).continuousOn
        fun x hx => ?_
      have hx' : x ∈ Ioo x₀ (x₀ + δ) := by simpa [interior_Icc] using hx
      rw [((hdf_diff x).hasDerivAt.const_mul s).deriv]
      exact hδ (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩)
        hx'.1.ne'
    refine ⟨fun hmin => ?_, fun hmax => ?_⟩
    · obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp hmin
      set m := min (δ / 2) (ε / 2)
      have hm_pos : 0 < m := lt_min (by linarith) (by linarith)
      have hm_δ : m ≤ δ / 2 := min_le_left _ _
      have hm_ε : m ≤ ε / 2 := min_le_right _ _
      rcases hs with rfl | rfl
      · have hlt : 1 * f (x₀ + m) < 1 * f x₀ :=
          hanti_R ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
        have hge : f x₀ ≤ f (x₀ + m) :=
          hε (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
        linarith
      · have hlt : -1 * f x₀ < -1 * f (x₀ - m) :=
          hanti_L ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
        have hge : f x₀ ≤ f (x₀ - m) :=
          hε (by
            rw [Real.dist_eq, show x₀ - m - x₀ = -m by ring, abs_neg, abs_of_pos hm_pos]
            linarith)
        linarith
    · obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp hmax
      set m := min (δ / 2) (ε / 2)
      have hm_pos : 0 < m := lt_min (by linarith) (by linarith)
      have hm_δ : m ≤ δ / 2 := min_le_left _ _
      have hm_ε : m ≤ ε / 2 := min_le_right _ _
      rcases hs with rfl | rfl
      · have hlt : 1 * f x₀ < 1 * f (x₀ - m) :=
          hanti_L ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
        have hle : f (x₀ - m) ≤ f x₀ :=
          hε (by
            rw [Real.dist_eq, show x₀ - m - x₀ = -m by ring, abs_neg, abs_of_pos hm_pos]
            linarith)
        linarith
      · have hlt : -1 * f (x₀ + m) < -1 * f x₀ :=
          hanti_R ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
        have hle : f (x₀ + m) ≤ f x₀ :=
          hε (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
        linarith
  have hC_mono : StrictMono C := (criticalInflectionCubic_strictMono ht hs).2
  set u := t / Real.sqrt 3
  have hu_pos : 0 < u := div_pos ht (Real.sqrt_pos.mpr (by norm_num))
  have hC_neg : C (-2 * u) ≤ 0 := by
    dsimp only [C, u]
    have hval : (-2 * (t / Real.sqrt 3)) ^ 3 -
        s * (t / Real.sqrt 3) * (-2 * (t / Real.sqrt 3)) ^ 2 +
        t ^ 2 * (-2 * (t / Real.sqrt 3)) + s * Real.sqrt 3 * t ^ 3 =
        (-14 + 5 * s) * (t ^ 3 / (3 * Real.sqrt 3)) := by
      field_simp [h3]
      rw [show Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 by ring, hsq3]
      ring
    rw [hval]
    have hneg : -14 + 5 * s ≤ 0 := by rcases hs with rfl | rfl <;> norm_num
    exact mul_nonpos_of_nonpos_of_nonneg hneg (by positivity)
  have hC_pos : 0 ≤ C (2 * u) := by
    dsimp only [C, u]
    have hval : (2 * (t / Real.sqrt 3)) ^ 3 -
        s * (t / Real.sqrt 3) * (2 * (t / Real.sqrt 3)) ^ 2 +
        t ^ 2 * (2 * (t / Real.sqrt 3)) + s * Real.sqrt 3 * t ^ 3 =
        (14 + 5 * s) * (t ^ 3 / (3 * Real.sqrt 3)) := by
      field_simp [h3]
      rw [show Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 by ring, hsq3]
      ring
    rw [hval]
    have hpos : 0 ≤ 14 + 5 * s := by rcases hs with rfl | rfl <;> norm_num
    exact mul_nonneg hpos (by positivity)
  obtain ⟨x_max, _, hCx_max⟩ := intermediate_value_Icc (by linarith : -2 * u ≤ 2 * u)
    hcont_C.continuousOn ⟨hC_neg, hC_pos⟩
  have hstat_iff : ∀ x : ℝ, deriv f x = 0 ↔ x = x₀ ∨ x = x_max := by
    intro x
    rw [hderiv_f]
    dsimp only [g]
    have hQne : Q x ^ 2 ≠ 0 := pow_ne_zero 2 (hQ_pos x).ne'
    rw [mul_eq_zero, mul_eq_zero, div_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero]
    simp only [neg_eq_zero, hpre_pos.ne', hQne, false_or, or_false]
    refine or_congr_right
      ⟨fun hCx => hC_mono.injective (hCx.trans hCx_max.symm), fun hx => hx ▸ hCx_max⟩
  have hx_ne : x_max ≠ x₀ := fun h => by
    rw [← h, hCx_max, mul_zero] at hsCx₀
    exact lt_irrefl 0 hsCx₀
  have hmono_max : StrictMonoOn f (Iic x_max) := by
    refine strictMonoOn_Iic_punctured hcont_f x₀ x_max fun x hx hxne => ?_
    rw [hderiv_f]
    dsimp only [g]
    have hCx_lt : C x < 0 := hCx_max ▸ hC_mono hx
    have hrew : (x - x₀) ^ 2 * (-(2 * t / (Real.pi * Real.sqrt 3)) * (C x / Q x ^ 2)) =
        (2 * t / (Real.pi * Real.sqrt 3)) * ((x - x₀) ^ 2 * (-C x) / Q x ^ 2) := by ring
    rw [hrew]
    exact mul_pos hpre_pos
      (div_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hxne)) (neg_pos.mpr hCx_lt))
        (sq_pos_of_pos (hQ_pos x)))
  have hanti_max : StrictAntiOn f (Ici x_max) := by
    refine strictAntiOn_Ici_punctured hcont_f x_max x₀ fun x hx hxne => ?_
    rw [hderiv_f]
    dsimp only [g]
    have hCx_gt : 0 < C x := hCx_max ▸ hC_mono hx
    have hrew : (x - x₀) ^ 2 * (-(2 * t / (Real.pi * Real.sqrt 3)) * (C x / Q x ^ 2)) =
        -((2 * t / (Real.pi * Real.sqrt 3)) * ((x - x₀) ^ 2 * C x / Q x ^ 2)) := by ring
    rw [hrew, neg_lt_zero]
    exact mul_pos hpre_pos
      (div_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hxne)) hCx_gt)
        (sq_pos_of_pos (hQ_pos x)))
  have hmax_le : ∀ x : ℝ, f x ≤ f x_max := fun x =>
    (le_or_gt x x_max).elim
      (fun h => hmono_max.monotoneOn h (mem_Iic.mpr le_rfl) h)
      (fun h => hanti_max.antitoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr h.le) h.le)
  have hmax_eq : ∀ x : ℝ, f x = f x_max ↔ x = x_max := by
    intro x
    refine ⟨fun heq => ?_, fun h => h ▸ rfl⟩
    by_contra hxne'
    rcases lt_or_gt_of_ne hxne' with hlt | hgt
    · exact (hmono_max (mem_Iic.mpr hlt.le) (mem_Iic.mpr le_rfl) hlt).ne heq
    · exact (hanti_max (mem_Ici.mpr le_rfl) (mem_Ici.mpr hgt.le) hgt).ne heq
  refine ⟨hd1, hd2, hd3, hsign_nhds, hno_ext.1, hno_ext.2, x_max, ⟨hmax_le, hmax_eq, hstat_iff⟩, ?_⟩
  rintro y ⟨hy_le, _, _⟩
  exact (hmax_eq y).mp (le_antisymm (hmax_le y) (hy_le x_max))

end Papers.arxiv_2212_06913

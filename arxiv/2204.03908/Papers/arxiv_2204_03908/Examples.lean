module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoxiao Cui, Yonghui Xia, "Second-order
   differential equation with indefinite and repulsive singularities", arXiv:2204.03908 (v3),
   https://arxiv.org/abs/2204.03908, DOI: https://doi.org/10.1007/s40840-023-01497-z. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2204_03908.Corollaries

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Illustrative Examples and Exact Kernel Constants (`Examples 4.1–4.3`)

This module formalizes Examples 4.1 (`(4.1)`), 4.2 (`(4.2)`), and 4.3 (`(4.3)`), proving the exact
period extrema of the oscillatory coefficients, the exact values of `G_*`, `G^*`, `M_G = 1 / 2`,
`σ`, and `δ` (together with a counterexample showing the paper's printed value `√(2 - √3) / 2` for
`M_G` violates the `|∂_t G| ≤ ·` bound at `(2π/3, 0)`), exact evaluation of `b̄⁺ = 2 / 3 + √3 / π`,
unconditional verification of `(H₁)`–`(H₄)`, and existence of positive `2π / 3`-periodic solutions
in all three examples.

## Main declarations

- `Papers.arxiv_2204_03908.exampleOmega`, `Papers.arxiv_2204_03908.exampleQ`,
  `Papers.arxiv_2204_03908.exampleB`, `Papers.arxiv_2204_03908.exampleC`,
  `Papers.arxiv_2204_03908.exampleE`, `Papers.arxiv_2204_03908.exampleRho1`,
  `Papers.arxiv_2204_03908.exampleXi`: shared period and oscillatory coefficient functions for
  Examples 4.1–4.3.
- `Papers.arxiv_2204_03908.periodicFunMin_exampleB`,
  `Papers.arxiv_2204_03908.periodicFunMin_exampleC`,
  `Papers.arxiv_2204_03908.periodicFunMin_exampleE`: exact period minima `b_* = -1`,
  `c_* = exp(-2)`, and `e_* = 9`.
- `Papers.arxiv_2204_03908.periodicGreenMin_example`,
  `Papers.arxiv_2204_03908.periodicGreenMax_example`,
  `Papers.arxiv_2204_03908.periodicGreenDtMax_example`,
  `Papers.arxiv_2204_03908.periodicConeSigma_example`,
  `Papers.arxiv_2204_03908.periodicConeDelta_example`,
  `Papers.arxiv_2204_03908.not_abs_periodicGreenDt_le_paper_val`: exact Green kernel extrema,
  cone constants `σ = 4√(2+√3)/(8+√(2-√3))` and `δ = (2-√3)/4`, and disproof of the paper's
  printed derivative supremum `√(2-√3)/2`.
- `Papers.arxiv_2204_03908.h2Condition_example`,
  `Papers.arxiv_2204_03908.h1Condition_example`,
  `Papers.arxiv_2204_03908.h3Condition_example`,
  `Papers.arxiv_2204_03908.bbarPlus_example`,
  `Papers.arxiv_2204_03908.h4Condition_example`: unconditional verification of `(H₁)`–`(H₄)` and
  the exact truncated average `b̄⁺ = 2/3 + √3/π`.
- `Papers.arxiv_2204_03908.example_4_1`, `Papers.arxiv_2204_03908.example_4_2`,
  `Papers.arxiv_2204_03908.example_4_3`: unconditional positive `2π / 3`-periodic solutions for
  equations `(4.1)`, `(4.2)`, and `(4.3)`.

## Source correspondence

- `indefinite-repulsive-2022-4-27.tex`:
  - Section 4 (Example 4.1, equation `(4.1)`): `periodicFunMin_exampleB`,
    `periodicFunMin_exampleC`, `periodicFunMin_exampleE`, `periodicGreenMin_example`,
    `periodicGreenMax_example`, `periodicGreenDtMax_example`, `periodicConeSigma_example`,
    `periodicConeDelta_example`, `not_abs_periodicGreenDt_le_paper_val`, `h2Condition_example`,
    `h1Condition_example`, `example_4_1`.
  - Section 4 (Example 4.2, equation `(4.2)`): `h3Condition_example`, `example_4_2`.
  - Section 4 (Example 4.3, equation `(4.3)`): `bbarPlus_example`,
    `h4Condition_example`, `example_4_3`.

## Formalization notes

- In Example 4.1 (`indefinite-repulsive-2022-4-27.tex`, lines 514–515), the source states
  `max |∂_t G(t, s)| = √(2 - √3) / 2`, which yields the printed values
  `σ = 4√(2+√3)/(10-√3)` and `δ = (2-√3)/(4√(2+√3))`. By Lemma 2.3 (`periodicGreenDtMax_const_zero`
  and `not_abs_periodicGreenDt_le_paper_val`), the actual supremum is `M_G = 1 / 2` (attained at
  `(2π/3, 0)`), giving `σ = 4√(2+√3)/(8+√(2-√3))` and `δ = (2-√3)/4`. All conditions `(H₁)`–`(H₄)`
  remain satisfied at `r = 1` with the corrected constants.
-/

@[expose] public section
noncomputable section

open Filter Metric Set Topology
open scoped Interval

namespace Papers.arxiv_2204_03908

open FunctionalSpaces FixedPoint

/-! ### 1. Shared Parameters, Periodicity, and Exact Extrema for Examples 4.1–4.3 -/

/-- Shared period `ω = 2π / 3` in Examples 4.1–4.3. -/
def exampleOmega : ℝ := 2 * Real.pi / 3

/-- Definitional equality expanding `Papers.arxiv_2204_03908.exampleOmega`. -/
theorem exampleOmega_def : exampleOmega = 2 * Real.pi / 3 := rfl

/-- Shared constant restoring coefficient `q(t) ≡ 1 / 40` in Examples 4.1–4.3. -/
def exampleQ : ℝ → ℝ := fun _ ↦ 1 / 40

/-- Definitional equality expanding `Papers.arxiv_2204_03908.exampleQ`. -/
theorem exampleQ_def : exampleQ = fun _ ↦ 1 / 40 := rfl

@[simp, grind =]
theorem exampleQ_apply (t : ℝ) : exampleQ t = 1 / 40 := rfl

/-- Shared indefinite weight `b(t) = 1 + 2 cos(3t)` in Examples 4.1–4.3. -/
def exampleB (t : ℝ) : ℝ := 1 + 2 * Real.cos (3 * t)

/-- Definitional equality expanding `Papers.arxiv_2204_03908.exampleB`. -/
theorem exampleB_def : exampleB = fun t ↦ 1 + 2 * Real.cos (3 * t) := rfl

@[simp, grind =]
theorem exampleB_apply (t : ℝ) : exampleB t = 1 + 2 * Real.cos (3 * t) := rfl

/-- Shared repulsive weight `c(t) = exp(2 sin(3t))` in Examples 4.1–4.3. -/
def exampleC (t : ℝ) : ℝ := Real.exp (2 * Real.sin (3 * t))

/-- Definitional equality expanding `Papers.arxiv_2204_03908.exampleC`. -/
theorem exampleC_def : exampleC = fun t ↦ Real.exp (2 * Real.sin (3 * t)) := rfl

@[simp, grind =]
theorem exampleC_apply (t : ℝ) : exampleC t = Real.exp (2 * Real.sin (3 * t)) := rfl

/-- Shared regular forcing `e(t) = 10 + cos(3t)` in Examples 4.1–4.3. -/
def exampleE (t : ℝ) : ℝ := 10 + Real.cos (3 * t)

/-- Definitional equality expanding `Papers.arxiv_2204_03908.exampleE`. -/
theorem exampleE_def : exampleE = fun t ↦ 10 + Real.cos (3 * t) := rfl

@[simp, grind =]
theorem exampleE_apply (t : ℝ) : exampleE t = 10 + Real.cos (3 * t) := rfl

/-- Shared indefinite singularity exponent `ρ₁ = 3 / 2` in Examples 4.1–4.3. -/
def exampleRho1 : ℝ := 3 / 2

/-- Definitional equality expanding `Papers.arxiv_2204_03908.exampleRho1`. -/
theorem exampleRho1_def : exampleRho1 = 3 / 2 := rfl

/-- Shared frequency parameter `ξ = √(q₀ / α) = 1 / 4` in Examples 4.1–4.3. -/
def exampleXi : ℝ := 1 / 4

/-- Definitional equality expanding `Papers.arxiv_2204_03908.exampleXi`. -/
theorem exampleXi_def : exampleXi = 1 / 4 := rfl

private lemma exampleOmega_pos : 0 < exampleOmega := by
  rw [exampleOmega_def]
  positivity [Real.pi_pos]

private lemma exampleXi_pos : 0 < exampleXi := by
  rw [exampleXi_def]
  norm_num

private lemma exampleXi_lt_pi_div_exampleOmega : exampleXi < Real.pi / exampleOmega := by
  have hdiv : Real.pi / (2 * Real.pi / 3) = 3 / 2 := by
    field_simp [Real.pi_ne_zero]
  rw [exampleXi_def, exampleOmega_def, hdiv]
  norm_num

private lemma transformExp_exampleRho1 : transformExp exampleRho1 = 2 / 5 := by
  rw [exampleRho1_def, transformExp_def]
  norm_num

private lemma constUndampedCoeff_exampleRho1_exampleXi :
    constUndampedCoeff exampleRho1 exampleXi = exampleQ := by
  ext _
  rw [constUndampedCoeff_apply, exampleQ_apply, transformExp_exampleRho1, exampleXi_def]
  norm_num

private lemma div_transformExp_exampleRho1 :
    (fun t ↦ exampleQ t / transformExp exampleRho1) = fun _ ↦ exampleXi ^ 2 := by
  ext _
  rw [exampleQ_apply, transformExp_exampleRho1, exampleXi_def]
  norm_num

private lemma continuous_exampleB : Continuous exampleB := by
  rw [exampleB_def]
  fun_prop

private lemma periodic_exampleB : Function.Periodic exampleB exampleOmega := fun t ↦ by
  rw [exampleB_apply, exampleB_apply, exampleOmega_def,
    show 3 * (t + 2 * Real.pi / 3) = 3 * t + 2 * Real.pi by ring, Real.cos_add_two_pi]

private lemma continuous_exampleC : Continuous exampleC := by
  rw [exampleC_def]
  fun_prop

private lemma periodic_exampleC : Function.Periodic exampleC exampleOmega := fun t ↦ by
  rw [exampleC_apply, exampleC_apply, exampleOmega_def,
    show 3 * (t + 2 * Real.pi / 3) = 3 * t + 2 * Real.pi by ring, Real.sin_add_two_pi]

private lemma exampleC_pos (t : ℝ) : 0 < exampleC t := by
  rw [exampleC_apply]
  exact Real.exp_pos _

private lemma continuous_exampleE : Continuous exampleE := by
  rw [exampleE_def]
  fun_prop

private lemma periodic_exampleE : Function.Periodic exampleE exampleOmega := fun t ↦ by
  rw [exampleE_apply, exampleE_apply, exampleOmega_def,
    show 3 * (t + 2 * Real.pi / 3) = 3 * t + 2 * Real.pi by ring, Real.cos_add_two_pi]

private lemma exampleE_pos (t : ℝ) : 0 < exampleE t := by
  rw [exampleE_apply]
  linarith [Real.neg_one_le_cos (3 * t)]

/-- Exact period minimum `b_* = -1` for `b(t) = 1 + 2 cos(3t)` on `[0, 2π / 3]`. -/
theorem periodicFunMin_exampleB : periodicFunMin exampleOmega exampleB = -1 := by
  refine le_antisymm ?_ ?_
  · have ht : Real.pi / 3 ∈ Icc 0 exampleOmega := by
      rw [exampleOmega_def]
      exact ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hle := periodicFunMin_le_of_mem_Icc continuous_exampleB ht
    rw [exampleB_apply, show 3 * (Real.pi / 3) = Real.pi by ring, Real.cos_pi] at hle
    linarith
  · obtain ⟨t, _, ht⟩ := exists_eq_periodicFunMin exampleOmega_pos.le continuous_exampleB
    rw [← ht, exampleB_apply]
    linarith [Real.neg_one_le_cos (3 * t)]

/-- Exact period minimum `c_* = exp(-2)` for `c(t) = exp(2 sin(3t))` on `[0, 2π / 3]`. -/
theorem periodicFunMin_exampleC : periodicFunMin exampleOmega exampleC = Real.exp (-2) := by
  refine le_antisymm ?_ ?_
  · have ht : Real.pi / 2 ∈ Icc 0 exampleOmega := by
      rw [exampleOmega_def]
      exact ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hle := periodicFunMin_le_of_mem_Icc continuous_exampleC ht
    have hsin : Real.sin (3 * (Real.pi / 2)) = -1 := by
      rw [show 3 * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]
    rw [exampleC_apply, hsin, show (2 : ℝ) * (-1) = -2 by norm_num] at hle
    exact hle
  · obtain ⟨t, _, ht⟩ := exists_eq_periodicFunMin exampleOmega_pos.le continuous_exampleC
    rw [← ht, exampleC_apply]
    exact Real.exp_le_exp.mpr (by linarith [Real.neg_one_le_sin (3 * t)])

/-- Exact period minimum `e_* = 9` for `e(t) = 10 + cos(3t)` on `[0, 2π / 3]`. -/
theorem periodicFunMin_exampleE : periodicFunMin exampleOmega exampleE = 9 := by
  refine le_antisymm ?_ ?_
  · have ht : Real.pi / 3 ∈ Icc 0 exampleOmega := by
      rw [exampleOmega_def]
      exact ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hle := periodicFunMin_le_of_mem_Icc continuous_exampleE ht
    rw [exampleE_apply, show 3 * (Real.pi / 3) = Real.pi by ring, Real.cos_pi] at hle
    linarith
  · obtain ⟨t, _, ht⟩ := exists_eq_periodicFunMin exampleOmega_pos.le continuous_exampleE
    rw [← ht, exampleE_apply]
    linarith [Real.neg_one_le_cos (3 * t)]

/-! ### 2. Exact Trigonometric Values at `π / 12` and Green Kernel Constants -/

private lemma sin_pi_div_twelve :
    Real.sin (Real.pi / 12) = Real.sqrt (2 - Real.sqrt 3) / 2 := by
  have hcos2 : Real.cos (2 * (Real.pi / 12)) = 1 - 2 * Real.sin (Real.pi / 12) ^ 2 := by
    linarith [Real.cos_two_mul (Real.pi / 12), Real.sin_sq_add_cos_sq (Real.pi / 12)]
  have hpi6 : 2 * (Real.pi / 12) = Real.pi / 6 := by ring
  rw [hpi6, Real.cos_pi_div_six] at hcos2
  have hsq : Real.sin (Real.pi / 12) ^ 2 = (2 - Real.sqrt 3) / 4 := by linarith
  have hsin_nn : 0 ≤ Real.sin (Real.pi / 12) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [← Real.sqrt_sq hsin_nn, hsq,
    Real.sqrt_div (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)])]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4]

private lemma cos_pi_div_twelve :
    Real.cos (Real.pi / 12) = Real.sqrt (2 + Real.sqrt 3) / 2 := by
  have hcos2 := Real.cos_two_mul (Real.pi / 12)
  have hpi6 : 2 * (Real.pi / 12) = Real.pi / 6 := by ring
  rw [hpi6, Real.cos_pi_div_six] at hcos2
  have hsq : Real.cos (Real.pi / 12) ^ 2 = (2 + Real.sqrt 3) / 4 := by linarith
  have hcos_nn : 0 ≤ Real.cos (Real.pi / 12) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [← Real.sqrt_sq hcos_nn, hsq, Real.sqrt_div (by positivity)]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4]

private lemma sqrt_three_gt : (173 / 100 : ℝ) < Real.sqrt 3 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

private lemma sqrt_three_lt : Real.sqrt 3 < 174 / 100 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

private lemma sqrt_two_sub_pos : 0 < Real.sqrt (2 - Real.sqrt 3) :=
  Real.sqrt_pos.mpr (by linarith [sqrt_three_lt])

private lemma sqrt_two_add_pos : 0 < Real.sqrt (2 + Real.sqrt 3) :=
  Real.sqrt_pos.mpr (by linarith [sqrt_three_gt])

private lemma sqrt_two_sub_mul_sqrt_two_add :
    Real.sqrt (2 - Real.sqrt 3) * Real.sqrt (2 + Real.sqrt 3) = 1 := by
  rw [← Real.sqrt_mul (by linarith [sqrt_three_lt])]
  have hsq : (2 - Real.sqrt 3) * (2 + Real.sqrt 3) = 1 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [hsq, Real.sqrt_one]

private lemma tan_pi_div_twelve : Real.tan (Real.pi / 12) = 2 - Real.sqrt 3 := by
  rw [Real.tan_eq_sin_div_cos, sin_pi_div_twelve, cos_pi_div_twelve]
  have hnum_pos := sqrt_two_sub_pos
  have hden_pos := sqrt_two_add_pos
  rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0), div_eq_iff hden_pos.ne']
  calc Real.sqrt (2 - Real.sqrt 3)
      = Real.sqrt (2 - Real.sqrt 3) * 1 := (mul_one _).symm
    _ = Real.sqrt (2 - Real.sqrt 3) * (Real.sqrt (2 - Real.sqrt 3) * Real.sqrt (2 + Real.sqrt 3)) :=
        by rw [sqrt_two_sub_mul_sqrt_two_add]
    _ = (Real.sqrt (2 - Real.sqrt 3) ^ 2) * Real.sqrt (2 + Real.sqrt 3) := by ring
    _ = (2 - Real.sqrt 3) * Real.sqrt (2 + Real.sqrt 3) := by
        rw [Real.sq_sqrt (by linarith [sqrt_three_lt])]

private lemma arg_example : exampleXi * exampleOmega / 2 = Real.pi / 12 := by
  rw [exampleXi_def, exampleOmega_def]
  ring

/-- Exact Green kernel minimum `G_* = 2 √(2 + √3) / √(2 - √3)` in Examples 4.1–4.3. -/
theorem periodicGreenMin_example :
    ODE.periodicGreenMin exampleOmega 0 (fun t ↦ exampleQ t / transformExp exampleRho1) =
      2 * Real.sqrt (2 + Real.sqrt 3) / Real.sqrt (2 - Real.sqrt 3) := by
  rw [div_transformExp_exampleRho1, ODE.periodicGreenMin_const_zero exampleOmega_pos exampleXi_pos
    exampleXi_lt_pi_div_exampleOmega, arg_example, cos_pi_div_twelve, sin_pi_div_twelve,
    exampleXi_def]
  have hne : Real.sqrt (2 - Real.sqrt 3) ≠ 0 := sqrt_two_sub_pos.ne'
  field_simp [hne]
  ring

/-- Exact Green kernel maximum `G^* = 4 / √(2 - √3)` in Examples 4.1–4.3. -/
theorem periodicGreenMax_example :
    ODE.periodicGreenMax exampleOmega 0 (fun t ↦ exampleQ t / transformExp exampleRho1) =
      4 / Real.sqrt (2 - Real.sqrt 3) := by
  rw [div_transformExp_exampleRho1, ODE.periodicGreenMax_const_zero exampleOmega_pos exampleXi_pos
    exampleXi_lt_pi_div_exampleOmega, arg_example, sin_pi_div_twelve, exampleXi_def]
  have hne : Real.sqrt (2 - Real.sqrt 3) ≠ 0 := sqrt_two_sub_pos.ne'
  field_simp [hne]

/-- Exact derivative kernel supremum `M_G = 1 / 2` in Examples 4.1–4.3. -/
theorem periodicGreenDtMax_example :
    ODE.periodicGreenDtMax exampleOmega 0 (fun t ↦ exampleQ t / transformExp exampleRho1) =
      1 / 2 := by
  rw [div_transformExp_exampleRho1, ODE.periodicGreenDtMax_const_zero exampleOmega_pos exampleXi_pos
    exampleXi_lt_pi_div_exampleOmega]

/-- Exact Harnack cone constant `σ = 4 √(2 + √3) / (8 + √(2 - √3))` in Examples 4.1–4.3. -/
theorem periodicConeSigma_example :
    ODE.periodicConeSigma exampleOmega 0 (fun t ↦ exampleQ t / transformExp exampleRho1) =
      4 * Real.sqrt (2 + Real.sqrt 3) / (8 + Real.sqrt (2 - Real.sqrt 3)) := by
  rw [div_transformExp_exampleRho1, ODE.periodicConeSigma_const_zero exampleOmega_pos exampleXi_pos
    exampleXi_lt_pi_div_exampleOmega, arg_example, cos_pi_div_twelve, sin_pi_div_twelve,
    exampleXi_def]
  have hden : 8 + Real.sqrt (2 - Real.sqrt 3) ≠ 0 := by
    have := sqrt_two_sub_pos; linarith
  field_simp [hden]
  ring

/-- Exact derivative cone constant `δ = (2 - √3) / 4` in Examples 4.1–4.3. -/
theorem periodicConeDelta_example :
    ODE.periodicConeDelta exampleOmega 0 (fun t ↦ exampleQ t / transformExp exampleRho1) =
      (2 - Real.sqrt 3) / 4 := by
  rw [div_transformExp_exampleRho1, ODE.periodicConeDelta_const_zero exampleOmega_pos exampleXi_pos
    exampleXi_lt_pi_div_exampleOmega, arg_example, tan_pi_div_twelve, exampleXi_def]
  ring

/-- Disproof of the source's stated derivative supremum `max |∂_t G(t, s)| = √(2 - √3) / 2` in
Example 4.1: at `(t, s) = (2π / 3, 0)` (with `s < t` in `[0, 2π / 3]`),
`|∂_t G(2π / 3, 0)| = 1 / 2 > √(2 - √3) / 2`. -/
theorem not_abs_periodicGreenDt_le_paper_val :
    Real.sqrt (2 - Real.sqrt 3) / 2 <
        ODE.periodicGreenDtMax exampleOmega 0 (fun t ↦ exampleQ t / transformExp exampleRho1) ∧
      ¬ ∀ t ∈ Icc 0 exampleOmega, ∀ s ∈ Icc 0 exampleOmega, t ≠ s →
        |ODE.periodicGreenDt exampleOmega 0 (fun t ↦ exampleQ t / transformExp exampleRho1) t s| ≤
          Real.sqrt (2 - Real.sqrt 3) / 2 := by
  have hsqrt_lt : Real.sqrt (2 - Real.sqrt 3) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    linarith [sqrt_three_gt]
  refine ⟨?_, fun hbound ↦ ?_⟩
  · rw [periodicGreenDtMax_example]
    linarith
  · have h_at := hbound exampleOmega ⟨exampleOmega_pos.le, le_rfl⟩ 0 ⟨le_rfl, exampleOmega_pos.le⟩
      exampleOmega_pos.ne'
    have hsin : Real.sin (exampleXi * exampleOmega / 2) ≠ 0 := by
      rw [arg_example, sin_pi_div_twelve]
      have := sqrt_two_sub_pos
      linarith
    have hlow := ODE.periodicGreenDtLower_const_zero (ω := exampleOmega) exampleXi_pos hsin
      exampleOmega 0
    have hdt : ODE.periodicGreenDt exampleOmega 0 (fun _ ↦ exampleXi ^ 2) exampleOmega 0 =
        ODE.periodicGreenDtLower 0 (fun _ ↦ exampleXi ^ 2) exampleOmega exampleOmega 0 := by
      simp [exampleOmega_pos.le]
    rw [div_transformExp_exampleRho1, hdt, hlow,
      show exampleXi * (exampleOmega - 0 - exampleOmega / 2) = exampleXi * exampleOmega / 2 by ring,
      abs_div, abs_neg, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (by
        rw [arg_example]; positivity [Real.pi_pos]) (by
        rw [arg_example]; linarith [Real.pi_pos])),
      abs_of_pos (by
        have hsin_pos : 0 < Real.sin (exampleXi * exampleOmega / 2) := by
          rw [arg_example, sin_pi_div_twelve]
          exact div_pos sqrt_two_sub_pos two_pos
        positivity)] at h_at
    have hhalf : Real.sin (exampleXi * exampleOmega / 2) /
        (2 * Real.sin (exampleXi * exampleOmega / 2)) = 1 / 2 := by
      field_simp [hsin]
    rw [hhalf] at h_at
    linarith

/-! ### 3. Verification of Conditions `(H₁)`–`(H₄)` at `r = 1` -/

private lemma sqrt_two_sub_bounds :
    (1 / 2 : ℝ) < Real.sqrt (2 - Real.sqrt 3) ∧ Real.sqrt (2 - Real.sqrt 3) < 52 / 100 := by
  refine ⟨?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]
    linarith [sqrt_three_lt]
  · rw [Real.sqrt_lt' (by norm_num)]
    linarith [sqrt_three_gt]

private lemma sqrt_two_add_bounds :
    (193 / 100 : ℝ) < Real.sqrt (2 + Real.sqrt 3) ∧ Real.sqrt (2 + Real.sqrt 3) < 194 / 100 := by
  refine ⟨?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]
    linarith [sqrt_three_gt]
  · rw [Real.sqrt_lt' (by norm_num)]
    linarith [sqrt_three_lt]

private lemma sigma_bounds :
    (9 / 10 : ℝ) <
        ODE.periodicConeSigma exampleOmega 0 (fun t ↦ exampleQ t / transformExp exampleRho1) ∧
      ODE.periodicConeSigma exampleOmega 0 (fun t ↦ exampleQ t / transformExp exampleRho1) < 1 := by
  rw [periodicConeSigma_example]
  have h1 := sqrt_two_sub_bounds
  have h2 := sqrt_two_add_bounds
  have hden_pos : 0 < 8 + Real.sqrt (2 - Real.sqrt 3) := by linarith [h1.1]
  refine ⟨(lt_div_iff₀ hden_pos).mpr (by nlinarith),
    (div_lt_one hden_pos).mpr (by linarith [h1.1, h2.2])⟩

private lemma greenMin_gt_seven :
    (7 : ℝ) <
      ODE.periodicGreenMin exampleOmega 0 (fun t ↦ exampleQ t / transformExp exampleRho1) := by
  rw [periodicGreenMin_example]
  have h1 := sqrt_two_sub_bounds
  have h2 := sqrt_two_add_bounds
  exact (lt_div_iff₀ sqrt_two_sub_pos).mpr (by nlinarith)

private lemma exp_neg_two_bounds : (1 / 8 : ℝ) < Real.exp (-2) ∧ Real.exp (-2) < 1 := by
  refine ⟨?_, Real.exp_lt_one_iff.mpr (by norm_num)⟩
  have he : Real.exp 1 < 272 / 100 := Real.exp_one_lt_d9.trans (by norm_num)
  have he2 : Real.exp 2 < 8 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos 2)]
  linarith

/-- Verification of `(H₂)` for Examples 4.1–4.3 using the true constants `M_G = 1 / 2`,
`σ = 4 √(2 + √3) / (8 + √(2 - √3))`, and `δ = (2 - √3) / 4`. -/
theorem h2Condition_example : H2Condition exampleOmega 0 exampleQ exampleRho1 := by
  rw [h2Condition_iff, periodicGreenMax_example, periodicGreenMin_example,
    periodicConeSigma_example, periodicConeDelta_example, transformExp_exampleRho1]
  have hsub := sqrt_two_sub_bounds
  have hadd := sqrt_two_add_bounds
  have hδ_pos : 0 < (2 - Real.sqrt 3) / 4 := by linarith [sqrt_three_lt]
  have hδ_lt : (2 - Real.sqrt 3) / 4 < 27 / 400 := by linarith [sqrt_three_gt]
  have hprod : ((2 - Real.sqrt 3) / 4) *
      (2 * Real.sqrt (2 + Real.sqrt 3) / Real.sqrt (2 - Real.sqrt 3)) = 1 / 2 := by
    have hsq : 2 - Real.sqrt 3 = Real.sqrt (2 - Real.sqrt 3) ^ 2 :=
      (Real.sq_sqrt (by linarith [sqrt_three_lt])).symm
    have hne : Real.sqrt (2 - Real.sqrt 3) ≠ 0 := sqrt_two_sub_pos.ne'
    calc ((2 - Real.sqrt 3) / 4) *
          (2 * Real.sqrt (2 + Real.sqrt 3) / Real.sqrt (2 - Real.sqrt 3))
        = ((Real.sqrt (2 - Real.sqrt 3) ^ 2) / 4) *
            (2 * Real.sqrt (2 + Real.sqrt 3) / Real.sqrt (2 - Real.sqrt 3)) := by rw [← hsq]
      _ = (Real.sqrt (2 - Real.sqrt 3) * Real.sqrt (2 + Real.sqrt 3)) / 2 := by
          field_simp [hne]; ring
      _ = 1 / 2 := by rw [sqrt_two_sub_mul_sqrt_two_add]
  rw [hprod]
  have hGmax_lt : 4 / Real.sqrt (2 - Real.sqrt 3) + 1 / 2 < 17 / 2 := by
    have hdiv : 4 / Real.sqrt (2 - Real.sqrt 3) < 8 :=
      (div_lt_iff₀ sqrt_two_sub_pos).mpr (by linarith)
    linarith
  have hσ_gt : 9 / 10 < 4 * Real.sqrt (2 + Real.sqrt 3) / (8 + Real.sqrt (2 - Real.sqrt 3)) := by
    have hden_pos : 0 < 8 + Real.sqrt (2 - Real.sqrt 3) := by linarith [hsub.1]
    exact (lt_div_iff₀ hden_pos).mpr (by nlinarith)
  have hω_lt : exampleOmega < 21 / 10 := by
    rw [exampleOmega_def]
    linarith [Real.pi_lt_d2]
  have hnum_lt :
      (1 - (2 / 5 : ℝ)) * (4 / Real.sqrt (2 - Real.sqrt 3) + 1 / 2) *
          ((2 - Real.sqrt 3) / 4) ^ 2 * exampleOmega <
        (3 / 5 : ℝ) * (17 / 2) * (27 / 400) ^ 2 * (21 / 10) := by
    have hp2 : ((2 - Real.sqrt 3) / 4) ^ 2 < (27 / 400 : ℝ) ^ 2 := by nlinarith
    have hp3 : (1 - (2 / 5 : ℝ)) * (4 / Real.sqrt (2 - Real.sqrt 3) + 1 / 2) <
        (3 / 5 : ℝ) * (17 / 2) := by linarith
    have hp4 : 0 < ((2 - Real.sqrt 3) / 4) ^ 2 := sq_pos_of_pos hδ_pos
    have ha := mul_lt_mul_of_pos_right hp3 hp4
    have hb := mul_lt_mul_of_pos_left hp2 (by norm_num : (0 : ℝ) < (3 / 5 : ℝ) * (17 / 2))
    have hc := mul_lt_mul_of_pos_right (ha.trans hb) exampleOmega_pos
    have hd := mul_lt_mul_of_pos_left hω_lt
      (by norm_num : (0 : ℝ) < (3 / 5 : ℝ) * (17 / 2) * (27 / 400) ^ 2)
    exact hc.trans hd
  exact (div_lt_one (by linarith)).mpr (by linarith)

private lemma h1_h3_first_conjunct_example :
    (1 / ODE.periodicConeSigma exampleOmega 0 (fun t ↦ exampleQ t / (2 / 5))) *
        (-(-1 : ℝ) / 9) ^ (1 / (1 - (2 / 5 : ℝ))) ≤ 1 := by
  have hσ := sigma_bounds
  have hbase_nn : (0 : ℝ) ≤ -(-1) / 9 := by norm_num
  have hbase_le : -(-1 : ℝ) / 9 ≤ 1 := by norm_num
  have hpow : (-(-1 : ℝ) / 9) ^ (1 / (1 - (2 / 5 : ℝ))) ≤ 1 / 9 := by
    have h1 : (-(-1 : ℝ) / 9) ^ (1 / (1 - (2 / 5 : ℝ))) ≤ (-(-1 : ℝ) / 9) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge' hbase_nn hbase_le (by norm_num) (by norm_num)
    linarith [Real.rpow_one (-(-1 : ℝ) / 9)]
  have hσ_pos : 0 < ODE.periodicConeSigma exampleOmega 0 (fun t ↦ exampleQ t / (2 / 5)) := by
    rw [← transformExp_exampleRho1]; linarith [hσ.1]
  have hinv : 0 < 1 / ODE.periodicConeSigma exampleOmega 0 (fun t ↦ exampleQ t / (2 / 5)) :=
    one_div_pos.mpr hσ_pos
  have hmul : (1 / ODE.periodicConeSigma exampleOmega 0 (fun t ↦ exampleQ t / (2 / 5))) *
        (-(-1 : ℝ) / 9) ^ (1 / (1 - (2 / 5 : ℝ))) ≤
      (1 / ODE.periodicConeSigma exampleOmega 0 (fun t ↦ exampleQ t / (2 / 5))) * (1 / 9) :=
    mul_le_mul_of_nonneg_left hpow hinv.le
  have hlt1 : (1 / ODE.periodicConeSigma exampleOmega 0 (fun t ↦ exampleQ t / (2 / 5))) *
      (1 / 9) ≤ 1 := by
    rw [one_div_mul_eq_div, div_le_one hσ_pos]
    rw [← transformExp_exampleRho1]
    linarith [hσ.1]
  exact hmul.trans hlt1

/-- Verification of `(H₁)` at `r = 1` for Example 4.1 (`ρ₁ = 3 / 2`, `ρ₂ = 13 / 10`). -/
theorem h1Condition_example :
    H1Condition exampleOmega 0 exampleQ exampleB exampleC exampleE exampleRho1 (13 / 10) 1 := by
  have hb_min : periodicFunMin exampleOmega exampleB ≤ 0 := by
    rw [periodicFunMin_exampleB]; norm_num
  have he_min : 0 < periodicFunMin exampleOmega exampleE := by
    rw [periodicFunMin_exampleE]; norm_num
  rw [h1Condition_of_nonpos hb_min he_min, periodicFunMin_exampleB, periodicFunMin_exampleC,
    periodicFunMin_exampleE, transformExp_exampleRho1]
  have hσ := sigma_bounds
  rw [transformExp_exampleRho1] at hσ
  refine ⟨h1_h3_first_conjunct_example, ?_⟩
  refine Real.one_le_rpow ?_ (by norm_num)
  have hG := greenMin_gt_seven
  rw [transformExp_exampleRho1] at hG
  have hexp := exp_neg_two_bounds
  have hω_gt : 2 < exampleOmega := by rw [exampleOmega_def]; linarith [Real.pi_gt_d2]
  have hσ_pow : ODE.periodicConeSigma exampleOmega 0 (fun t ↦ exampleQ t / (2 / 5)) ≤
      ODE.periodicConeSigma exampleOmega 0
        (fun t ↦ exampleQ t / (2 / 5)) ^ (1 - (2 / 5 : ℝ) - 2 / 5 * (13 / 10)) := by
    have h1 : ODE.periodicConeSigma exampleOmega 0 (fun t ↦ exampleQ t / (2 / 5)) ^ (1 : ℝ) ≤
        ODE.periodicConeSigma exampleOmega 0
          (fun t ↦ exampleQ t / (2 / 5)) ^ (1 - (2 / 5 : ℝ) - 2 / 5 * (13 / 10)) :=
      Real.rpow_le_rpow_of_exponent_ge' (by linarith [hσ.1]) hσ.2.le (by norm_num) (by norm_num)
    rw [Real.rpow_one] at h1
    exact h1
  have hcoeff_gt : 1 ≤ ODE.periodicGreenMin exampleOmega 0 (fun t ↦ exampleQ t / (2 / 5)) *
      Real.exp (-2) * exampleOmega *
      ODE.periodicConeSigma exampleOmega 0 (fun t ↦ exampleQ t / (2 / 5)) / (2 / 5) := by
    have h1 : 7 * (1 / 8 : ℝ) <
        ODE.periodicGreenMin exampleOmega 0 (fun t ↦ exampleQ t / (2 / 5)) *
          Real.exp (-2) := by nlinarith [hG, hexp.1]
    have h2 : 7 * (1 / 8 : ℝ) * 2 <
        ODE.periodicGreenMin exampleOmega 0 (fun t ↦ exampleQ t / (2 / 5)) *
          Real.exp (-2) * exampleOmega := by nlinarith [hω_gt]
    have h3 : 7 * (1 / 8 : ℝ) * 2 * (9 / 10) <
        ODE.periodicGreenMin exampleOmega 0 (fun t ↦ exampleQ t / (2 / 5)) *
          Real.exp (-2) * exampleOmega *
          ODE.periodicConeSigma exampleOmega 0 (fun t ↦ exampleQ t / (2 / 5)) :=
      by nlinarith [hσ.1]
    linarith
  have hmono : ODE.periodicGreenMin exampleOmega 0 (fun t ↦ exampleQ t / (2 / 5)) *
        Real.exp (-2) * exampleOmega *
        ODE.periodicConeSigma exampleOmega 0 (fun t ↦ exampleQ t / (2 / 5)) / (2 / 5) ≤
      ODE.periodicGreenMin exampleOmega 0 (fun t ↦ exampleQ t / (2 / 5)) *
        Real.exp (-2) * exampleOmega *
        ODE.periodicConeSigma exampleOmega 0
          (fun t ↦ exampleQ t / (2 / 5)) ^ (1 - (2 / 5 : ℝ) - 2 / 5 * (13 / 10)) / (2 / 5) := by
    refine div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hσ_pow (by positivity [hexp.1])) (by norm_num)
  exact hcoeff_gt.trans hmono

/-- Verification of `(H₃)` at `r = 1` for Example 4.2 (`ρ₁ = 3 / 2`, `ρ₂ = 2`). -/
theorem h3Condition_example :
    H3Condition exampleOmega 0 exampleQ exampleB exampleC exampleE exampleRho1 2 1 := by
  have hb_min : periodicFunMin exampleOmega exampleB ≤ 0 := by
    rw [periodicFunMin_exampleB]; norm_num
  have he_min : 0 < periodicFunMin exampleOmega exampleE := by
    rw [periodicFunMin_exampleE]; norm_num
  rw [h3Condition_of_nonpos hb_min he_min, periodicFunMin_exampleB, periodicFunMin_exampleC,
    periodicFunMin_exampleE, transformExp_exampleRho1]
  refine ⟨h1_h3_first_conjunct_example, ?_⟩
  refine Real.one_le_rpow ?_ (by norm_num)
  have hG := greenMin_gt_seven
  rw [transformExp_exampleRho1] at hG
  have hexp := exp_neg_two_bounds
  have hω_gt : 2 < exampleOmega := by rw [exampleOmega_def]; linarith [Real.pi_gt_d2]
  have h1 : 7 * (1 / 8 : ℝ) <
      ODE.periodicGreenMin exampleOmega 0 (fun t ↦ exampleQ t / (2 / 5)) *
        Real.exp (-2) := by nlinarith [hG, hexp.1]
  have h2 : 7 * (1 / 8 : ℝ) * 2 <
      ODE.periodicGreenMin exampleOmega 0 (fun t ↦ exampleQ t / (2 / 5)) *
        Real.exp (-2) * exampleOmega := by nlinarith [hω_gt]
  linarith

/-- Exact truncated period average `b̄⁺ = (1 / ω) ∫₀^ω max(0, 1 + 2 cos(3t)) dt = 2 / 3 + √3 / π`
in Example 4.3. -/
theorem bbarPlus_example :
    (1 / exampleOmega) * ∫ t in (0 : ℝ)..exampleOmega, max 0 (exampleB t) =
      2 / 3 + Real.sqrt 3 / Real.pi := by
  let f : ℝ → ℝ := fun t ↦ max 0 (exampleB t)
  have hf_per : Function.Periodic f exampleOmega := fun t ↦ by
    dsimp only [f]; rw [periodic_exampleB t]
  have hf_cont : Continuous f := continuous_const.max continuous_exampleB
  have hshift : ∫ t in (0 : ℝ)..exampleOmega, f t =
      ∫ t in (-Real.pi / 3)..(Real.pi / 3), f t := by
    have h := hf_per.intervalIntegral_add_eq 0 (-Real.pi / 3)
    have h0 : 0 + exampleOmega = exampleOmega := zero_add _
    have h1 : -Real.pi / 3 + exampleOmega = Real.pi / 3 := by
      rw [exampleOmega_def]; ring
    rw [h0, h1] at h
    exact h
  have hsplit1 : ∫ t in (-Real.pi / 3)..(Real.pi / 3), f t =
      (∫ t in (-Real.pi / 3)..(-2 * Real.pi / 9), f t) +
        ∫ t in (-2 * Real.pi / 9)..(Real.pi / 3), f t :=
    (intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable _ _)
      (hf_cont.intervalIntegrable _ _)).symm
  have hsplit2 : ∫ t in (-2 * Real.pi / 9)..(Real.pi / 3), f t =
      (∫ t in (-2 * Real.pi / 9)..(2 * Real.pi / 9), f t) +
        ∫ t in (2 * Real.pi / 9)..(Real.pi / 3), f t :=
    (intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable _ _)
      (hf_cont.intervalIntegrable _ _)).symm
  have hcos_2pi3 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    ring
  have hleft : ∫ t in (-Real.pi / 3)..(-2 * Real.pi / 9), f t = 0 := by
    have hzero : EqOn f (fun _ ↦ (0 : ℝ)) (uIcc (-Real.pi / 3) (-2 * Real.pi / 9)) :=
      fun t ht ↦ by
        rw [uIcc_of_le (by linarith [Real.pi_pos])] at ht
        have h3 : -3 * t ∈ Icc (2 * Real.pi / 3) Real.pi :=
          ⟨by linarith [ht.2], by linarith [ht.1]⟩
        have hle : Real.cos (3 * t) ≤ Real.cos (2 * Real.pi / 3) := by
          rw [← Real.cos_neg (3 * t)]
          exact Real.antitoneOn_cos
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos, h3.1], by linarith [h3.2]⟩ (by linarith [h3.1])
        rw [hcos_2pi3] at hle
        dsimp only [f]
        rw [exampleB_apply]
        exact max_eq_left (by linarith)
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
  have hright : ∫ t in (2 * Real.pi / 9)..(Real.pi / 3), f t = 0 := by
    have hzero : EqOn f (fun _ ↦ (0 : ℝ)) (uIcc (2 * Real.pi / 9) (Real.pi / 3)) :=
      fun t ht ↦ by
        rw [uIcc_of_le (by linarith [Real.pi_pos])] at ht
        have h3 : 3 * t ∈ Icc (2 * Real.pi / 3) Real.pi := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hle : Real.cos (3 * t) ≤ Real.cos (2 * Real.pi / 3) :=
          Real.antitoneOn_cos
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos, h3.1], h3.2⟩ h3.1
        rw [hcos_2pi3] at hle
        dsimp only [f]
        rw [exampleB_apply]
        exact max_eq_left (by linarith)
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
  have hmid : ∫ t in (-2 * Real.pi / 9)..(2 * Real.pi / 9), f t =
      4 * Real.pi / 9 + 2 * Real.sqrt 3 / 3 := by
    have heq : EqOn f (fun t ↦ 1 + 2 * Real.cos (3 * t))
        (uIcc (-2 * Real.pi / 9) (2 * Real.pi / 9)) := fun t ht ↦ by
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at ht
      have habs : |3 * t| ≤ 2 * Real.pi / 3 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hge : Real.cos (2 * Real.pi / 3) ≤ Real.cos (3 * t) := by
        rw [← Real.cos_abs (3 * t)]
        exact Real.antitoneOn_cos ⟨abs_nonneg _, habs.trans (by linarith [Real.pi_pos])⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ habs
      rw [hcos_2pi3] at hge
      dsimp only [f]
      rw [exampleB_apply]
      exact max_eq_right (by linarith)
    rw [intervalIntegral.integral_congr heq]
    have hderiv : ∀ t ∈ uIcc (-2 * Real.pi / 9) (2 * Real.pi / 9),
        HasDerivAt (fun x ↦ x + (2 / 3) * Real.sin (3 * x)) (1 + 2 * Real.cos (3 * t)) t :=
      fun t _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ x) 1 t := hasDerivAt_id' t
        have h2 : HasDerivAt (fun x : ℝ ↦ 3 * x) 3 t := by
          simpa using (hasDerivAt_id' t).const_mul (3 : ℝ)
        have h3 : HasDerivAt (fun x : ℝ ↦ (2 / 3) * Real.sin (3 * x))
            ((2 / 3) * (Real.cos (3 * t) * 3)) t := (h2.sin).const_mul (2 / 3)
        exact (h1.add h3).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (continuous_exampleB.intervalIntegrable _ _)]
    have hsin_p : Real.sin (3 * (2 * Real.pi / 9)) = Real.sqrt 3 / 2 := by
      rw [show 3 * (2 * Real.pi / 9) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_three]
    have hsin_n : Real.sin (3 * (-2 * Real.pi / 9)) = -(Real.sqrt 3 / 2) := by
      rw [show 3 * (-2 * Real.pi / 9) = -(3 * (2 * Real.pi / 9)) by ring, Real.sin_neg, hsin_p]
    rw [hsin_p, hsin_n]
    ring
  change (1 / exampleOmega) * ∫ t in (0 : ℝ)..exampleOmega, f t = 2 / 3 + Real.sqrt 3 / Real.pi
  rw [hshift, hsplit1, hsplit2, hleft, hright, hmid, zero_add, add_zero, exampleOmega_def]
  field_simp [Real.pi_ne_zero]
  ring

/-- Verification of `(H₄)` at `r = 1` and `b_* + c_* < 0` for Example 4.3 (`ρ₁ = ρ₂ = 3 / 2`). -/
theorem h4Condition_example :
    periodicFunMin exampleOmega exampleB + periodicFunMin exampleOmega exampleC < 0 ∧
      H4Condition exampleOmega 0 exampleQ exampleB exampleC exampleE exampleRho1 1 := by
  have hexp := exp_neg_two_bounds
  have hbc : periodicFunMin exampleOmega exampleB + periodicFunMin exampleOmega exampleC < 0 := by
    rw [periodicFunMin_exampleB, periodicFunMin_exampleC]
    linarith [hexp.2]
  refine ⟨hbc, ?_⟩
  rw [h4Condition_iff, periodicFunMin_exampleB, periodicFunMin_exampleC, periodicFunMin_exampleE,
    transformExp_exampleRho1,
    show (1 / exampleOmega) * ∫ t in (0 : ℝ)..exampleOmega, max 0 (exampleB t) =
      2 / 3 + Real.sqrt 3 / Real.pi from bbarPlus_example]
  have hσ := sigma_bounds
  refine ⟨?_, ?_⟩
  · have hnum_nn : 0 ≤ -((-1 : ℝ) + Real.exp (-2)) / 9 := by linarith [hexp.1]
    have hnum_lt : -((-1 : ℝ) + Real.exp (-2)) / 9 < 1 / 9 := by linarith [Real.exp_pos (-2)]
    have hpow_le : (-((-1 : ℝ) + Real.exp (-2)) / 9) ^ (1 / (1 - (2 / 5 : ℝ))) ≤
        -((-1 : ℝ) + Real.exp (-2)) / 9 := by
      have h1 := Real.rpow_le_rpow_of_exponent_ge' hnum_nn (by linarith) (by norm_num)
        (by norm_num : (1 : ℝ) ≤ 1 / (1 - (2 / 5 : ℝ)))
      linarith [Real.rpow_one (-((-1 : ℝ) + Real.exp (-2)) / 9)]
    have hσ_pos : 0 < ODE.periodicConeSigma exampleOmega 0 (fun t ↦ exampleQ t / (2 / 5)) := by
      rw [← transformExp_exampleRho1]; linarith [hσ.1]
    have hinv_pos : 0 < 1 / ODE.periodicConeSigma exampleOmega 0 (fun t ↦ exampleQ t / (2 / 5)) :=
      one_div_pos.mpr hσ_pos
    have h1 : (1 / ODE.periodicConeSigma exampleOmega 0 (fun t ↦ exampleQ t / (2 / 5))) *
          (-((-1 : ℝ) + Real.exp (-2)) / 9) ^ (1 / (1 - (2 / 5 : ℝ))) <
        (1 / ODE.periodicConeSigma exampleOmega 0 (fun t ↦ exampleQ t / (2 / 5))) * (1 / 9) :=
      mul_lt_mul_of_pos_left (hpow_le.trans_lt hnum_lt) hinv_pos
    have h2 : (1 / ODE.periodicConeSigma exampleOmega 0 (fun t ↦ exampleQ t / (2 / 5))) *
        (1 / 9) < 1 := by
      rw [one_div_mul_eq_div, div_lt_one hσ_pos]
      rw [← transformExp_exampleRho1]
      linarith [hσ.1]
    exact h1.trans h2
  · have hG := greenMin_gt_seven
    rw [transformExp_exampleRho1] at hG
    have hω_gt : 2 < exampleOmega := by rw [exampleOmega_def]; linarith [Real.pi_gt_d2]
    have hbbar_gt : (2 / 3 : ℝ) < 2 / 3 + Real.sqrt 3 / Real.pi := by
      have : 0 < Real.sqrt 3 / Real.pi := div_pos (Real.sqrt_pos.mpr (by norm_num)) Real.pi_pos
      linarith
    have h1 : (7 : ℝ) * (2 / 3) <
        ODE.periodicGreenMin exampleOmega 0 (fun t ↦ exampleQ t / (2 / 5)) *
          (2 / 3 + Real.sqrt 3 / Real.pi) := by nlinarith [hG, hbbar_gt]
    have h2 : (7 : ℝ) * (2 / 3) * 2 <
        ODE.periodicGreenMin exampleOmega 0 (fun t ↦ exampleQ t / (2 / 5)) *
          (2 / 3 + Real.sqrt 3 / Real.pi) * exampleOmega := by nlinarith [hω_gt]
    linarith

/-! ### 4. Existence of Positive Periodic Solutions for Examples 4.1–4.3 -/

/-- **Example 4.1 (`(4.1)`)**: equation
`x'' + (1 / 40) x = (1 + 2 cos(3t)) / x^(3/2) + exp(2 sin(3t)) / x^(13/10) + 10 + cos(3t)`
admits at least one positive `(2π / 3)`-periodic solution `x = y ^ (2 / 5)` with
`y ∈ coneAnnulus K 1 R`. -/
theorem example_4_1 :
    ∃ R > (1 : ℝ), ∃ y ∈ coneAnnulus (posPeriodicCone exampleOmega
        (ODE.periodicConeSigma exampleOmega 0
          (fun t ↦ exampleQ t / transformExp exampleRho1))
        (ODE.periodicConeDelta exampleOmega 0
          (fun t ↦ exampleQ t / transformExp exampleRho1))) 1 R,
      IsTransformedSol exampleOmega 0 exampleQ exampleB exampleC exampleE exampleRho1 (13 / 10) y ∧
        IsUndampedSol exampleOmega exampleQ exampleB exampleC exampleE exampleRho1 (13 / 10)
          (fun t ↦ (y t) ^ transformExp exampleRho1) := by
  have hξ_lt : exampleXi < Real.pi / exampleOmega := exampleXi_lt_pi_div_exampleOmega
  have hH2 : H2Condition exampleOmega 0 (constUndampedCoeff exampleRho1 exampleXi) exampleRho1 := by
    rw [constUndampedCoeff_exampleRho1_exampleXi]; exact h2Condition_example
  have hH1 : H1Condition exampleOmega 0 (constUndampedCoeff exampleRho1 exampleXi)
      exampleB exampleC exampleE exampleRho1 (13 / 10) 1 := by
    rw [constUndampedCoeff_exampleRho1_exampleXi]; exact h1Condition_example
  obtain ⟨R, hrR, y, hy_ann, hy_t, hy_s⟩ := corollary_3_1 exampleOmega_pos
    (by norm_num : (0 : ℝ) < 13 / 10) (by rw [exampleRho1_def]; norm_num) exampleXi_pos hξ_lt
    continuous_exampleB periodic_exampleB continuous_exampleC periodic_exampleC exampleC_pos
    continuous_exampleE periodic_exampleE exampleE_pos hH2 one_pos hH1
  rw [constUndampedCoeff_exampleRho1_exampleXi] at hy_ann hy_t hy_s
  exact ⟨R, hrR, y, hy_ann, hy_t, hy_s⟩

/-- **Example 4.2 (`(4.2)`)**: equation
`x'' + (1 / 40) x = (1 + 2 cos(3t)) / x^(3/2) + exp(2 sin(3t)) / x^2 + 10 + cos(3t)`
admits at least one positive `(2π / 3)`-periodic solution `x = y ^ (2 / 5)` with
`y ∈ coneAnnulus K 1 R`. -/
theorem example_4_2 :
    ∃ R > (1 : ℝ), ∃ y ∈ coneAnnulus (posPeriodicCone exampleOmega
        (ODE.periodicConeSigma exampleOmega 0
          (fun t ↦ exampleQ t / transformExp exampleRho1))
        (ODE.periodicConeDelta exampleOmega 0
          (fun t ↦ exampleQ t / transformExp exampleRho1))) 1 R,
      IsTransformedSol exampleOmega 0 exampleQ exampleB exampleC exampleE exampleRho1 2 y ∧
        IsUndampedSol exampleOmega exampleQ exampleB exampleC exampleE exampleRho1 2
          (fun t ↦ (y t) ^ transformExp exampleRho1) := by
  have hξ_lt : exampleXi < Real.pi / exampleOmega := exampleXi_lt_pi_div_exampleOmega
  have hH2 : H2Condition exampleOmega 0 (constUndampedCoeff exampleRho1 exampleXi) exampleRho1 := by
    rw [constUndampedCoeff_exampleRho1_exampleXi]; exact h2Condition_example
  have hH3 : H3Condition exampleOmega 0 (constUndampedCoeff exampleRho1 exampleXi)
      exampleB exampleC exampleE exampleRho1 2 1 := by
    rw [constUndampedCoeff_exampleRho1_exampleXi]; exact h3Condition_example
  obtain ⟨R, hrR, y, hy_ann, hy_t, hy_s⟩ := corollary_3_2 exampleOmega_pos
    (by rw [exampleRho1_def]; norm_num) (by rw [exampleRho1_def]; norm_num) exampleXi_pos hξ_lt
    continuous_exampleB periodic_exampleB continuous_exampleC periodic_exampleC exampleC_pos
    continuous_exampleE periodic_exampleE exampleE_pos hH2 one_pos hH3
  rw [constUndampedCoeff_exampleRho1_exampleXi] at hy_ann hy_t hy_s
  exact ⟨R, hrR, y, hy_ann, hy_t, hy_s⟩

/-- **Example 4.3 (`(4.3)`)**: equation
`x'' + (1 / 40) x = (1 + 2 cos(3t)) / x^(3/2) + exp(2 sin(3t)) / x^(3/2) + 10 + cos(3t)`
admits at least one positive `(2π / 3)`-periodic solution `x = y ^ (2 / 5)` with
`y ∈ coneAnnulus K 1 R`. -/
theorem example_4_3 :
    ∃ R > (1 : ℝ), ∃ y ∈ coneAnnulus (posPeriodicCone exampleOmega
        (ODE.periodicConeSigma exampleOmega 0
          (fun t ↦ exampleQ t / transformExp exampleRho1))
        (ODE.periodicConeDelta exampleOmega 0
          (fun t ↦ exampleQ t / transformExp exampleRho1))) 1 R,
      IsTransformedSol exampleOmega 0 exampleQ exampleB exampleC exampleE
          exampleRho1 exampleRho1 y ∧
        IsUndampedSol exampleOmega exampleQ exampleB exampleC exampleE exampleRho1 exampleRho1
          (fun t ↦ (y t) ^ transformExp exampleRho1) := by
  have hξ_lt : exampleXi < Real.pi / exampleOmega := exampleXi_lt_pi_div_exampleOmega
  have hH2 : H2Condition exampleOmega 0 (constUndampedCoeff exampleRho1 exampleXi) exampleRho1 := by
    rw [constUndampedCoeff_exampleRho1_exampleXi]; exact h2Condition_example
  have h4 := h4Condition_example
  have hH4 : H4Condition exampleOmega 0 (constUndampedCoeff exampleRho1 exampleXi)
      exampleB exampleC exampleE exampleRho1 1 := by
    rw [constUndampedCoeff_exampleRho1_exampleXi]; exact h4.2
  obtain ⟨R, hrR, y, hy_ann, hy_t, hy_s⟩ := corollary_3_3_case_two exampleOmega_pos
    (by rw [exampleRho1_def]; norm_num) rfl exampleXi_pos hξ_lt
    continuous_exampleB periodic_exampleB continuous_exampleC periodic_exampleC
    (fun t ↦ (exampleC_pos t).le) continuous_exampleE periodic_exampleE exampleE_pos
    hH2 h4.1 one_pos hH4
  rw [constUndampedCoeff_exampleRho1_exampleXi] at hy_ann hy_t hy_s
  exact ⟨R, hrR, y, hy_ann, hy_t, hy_s⟩

/-- Unconditional witness showing `H1Condition` is inhabited for positive `b ≡ 1` (`b_* = 1 > 0`),
complementing the negative-`b_*` regime in Example 4.1. -/
theorem h1Condition_pos_b_example :
    H1Condition exampleOmega 0 exampleQ (fun _ ↦ 1) exampleC exampleE exampleRho1 (13 / 10) 1 := by
  have h1 := (h1Condition_iff exampleOmega 0 exampleQ exampleB exampleC exampleE exampleRho1
    (13 / 10) 1).mp h1Condition_example
  refine (h1Condition_iff exampleOmega 0 exampleQ (fun _ ↦ 1) exampleC exampleE exampleRho1
    (13 / 10) 1).mpr ⟨?_, h1.2⟩
  rw [periodicFunMin_const exampleOmega_pos.le, periodicFunMin_exampleE]
  rw [max_eq_left (by norm_num : -(1 : ℝ) / 9 ≤ 0), transformExp_exampleRho1,
    Real.zero_rpow (by norm_num), mul_zero]
  exact zero_le_one

/-- Unconditional witness instantiating Corollary 3.3 (Case I, `0 ≤ b_* + c_*`) on
`ω = 2π / 3`, `q ≡ 1 / 40`, `b ≡ 1`, `c(t) = exp(2 sin(3t))`, `e(t) = 10 + cos(3t)`. -/
theorem corollary_3_3_case_one_witness :
    ∃ r > 0, ∃ R > r, ∃ y ∈ coneAnnulus (posPeriodicCone exampleOmega
        (ODE.periodicConeSigma exampleOmega 0
          (fun t ↦ exampleQ t / transformExp exampleRho1))
        (ODE.periodicConeDelta exampleOmega 0
          (fun t ↦ exampleQ t / transformExp exampleRho1))) r R,
      IsTransformedSol exampleOmega 0 exampleQ (fun _ ↦ 1) exampleC exampleE
          exampleRho1 exampleRho1 y ∧
        IsUndampedSol exampleOmega exampleQ (fun _ ↦ 1) exampleC exampleE exampleRho1 exampleRho1
          (fun t ↦ (y t) ^ transformExp exampleRho1) := by
  have hH2 : H2Condition exampleOmega 0 (constUndampedCoeff exampleRho1 exampleXi) exampleRho1 := by
    rw [constUndampedCoeff_exampleRho1_exampleXi]; exact h2Condition_example
  have hbc : 0 ≤ periodicFunMin exampleOmega (fun _ : ℝ ↦ (1 : ℝ)) +
      periodicFunMin exampleOmega exampleC := by
    rw [periodicFunMin_const exampleOmega_pos.le, periodicFunMin_exampleC]
    positivity
  obtain ⟨r, hr, R, hrR, y, hy_ann, hy_t, hy_s⟩ := corollary_3_3_case_one exampleOmega_pos
    (by rw [exampleRho1_def]; norm_num) rfl exampleXi_pos exampleXi_lt_pi_div_exampleOmega
    continuous_const (fun _ ↦ rfl) continuous_exampleC periodic_exampleC continuous_exampleE
    periodic_exampleE exampleE_pos hH2 hbc
  rw [constUndampedCoeff_exampleRho1_exampleXi] at hy_ann hy_t hy_s
  exact ⟨r, hr, R, hrR, y, hy_ann, hy_t, hy_s⟩

/-- Unconditional witness instantiating `remark_chengCui2021_special_case` (`c ≡ 0`, Case I
`b_* ≥ 0`) on `ω = 2π / 3`, `q ≡ 1 / 40`, `b ≡ 1`, `e(t) = 10 + cos(3t)`, `ρ₁ = 3 / 2`. -/
theorem remark_chengCui2021_witness :
    ∃ x : ℝ → ℝ, Function.Periodic x exampleOmega ∧ ContDiff ℝ 2 x ∧ (∀ t, 0 < x t) ∧
      ∀ t, iteratedDeriv 2 x t + exampleQ t * x t = 1 / (x t) ^ exampleRho1 + exampleE t := by
  have hH2 : H2Condition exampleOmega 0 (constUndampedCoeff exampleRho1 exampleXi) exampleRho1 := by
    rw [constUndampedCoeff_exampleRho1_exampleXi]; exact h2Condition_example
  have hb : 0 ≤ periodicFunMin exampleOmega (fun _ : ℝ ↦ (1 : ℝ)) := by
    rw [periodicFunMin_const exampleOmega_pos.le]; exact zero_le_one
  obtain ⟨x, hper, hc2, hpos, heq⟩ := remark_chengCui2021_special_case exampleOmega_pos
    (by rw [exampleRho1_def]; norm_num) exampleXi_pos exampleXi_lt_pi_div_exampleOmega
    continuous_const (fun _ ↦ rfl) continuous_exampleE periodic_exampleE exampleE_pos hH2
    (Or.inl hb)
  rw [constUndampedCoeff_exampleRho1_exampleXi] at heq
  exact ⟨x, hper, hc2, hpos, heq⟩

/-- Unconditional witness instantiating `remark_chengCui2021_special_case` (`c ≡ 0`, Case II
indefinite weight `b_* = -1 < 0`) on `ω = 2π / 3`, `q ≡ 1 / 40`, `b(t) = 1 + 2 cos(3t)`,
`e(t) = 10 + cos(3t)`, `ρ₁ = 3 / 2`. -/
theorem remark_chengCui2021_indefinite_witness :
    ∃ x : ℝ → ℝ, Function.Periodic x exampleOmega ∧ ContDiff ℝ 2 x ∧ (∀ t, 0 < x t) ∧
      ∀ t, iteratedDeriv 2 x t + exampleQ t * x t =
        exampleB t / (x t) ^ exampleRho1 + exampleE t := by
  have hH2 : H2Condition exampleOmega 0 (constUndampedCoeff exampleRho1 exampleXi) exampleRho1 := by
    rw [constUndampedCoeff_exampleRho1_exampleXi]; exact h2Condition_example
  have hb_neg : periodicFunMin exampleOmega exampleB < 0 := by
    rw [periodicFunMin_exampleB]; norm_num
  have hH4 : H4Condition exampleOmega 0 (constUndampedCoeff exampleRho1 exampleXi)
      exampleB (fun _ ↦ 0) exampleE exampleRho1 1 := by
    rw [constUndampedCoeff_exampleRho1_exampleXi, h4Condition_iff,
      periodicFunMin_exampleB, periodicFunMin_const exampleOmega_pos.le, periodicFunMin_exampleE,
      transformExp_exampleRho1,
      show (1 / exampleOmega) * ∫ t in (0 : ℝ)..exampleOmega, max 0 (exampleB t) =
        2 / 3 + Real.sqrt 3 / Real.pi from bbarPlus_example]
    have h4 := (h4Condition_iff exampleOmega 0 exampleQ exampleB exampleC exampleE
      exampleRho1 1).mp h4Condition_example.2
    rw [transformExp_exampleRho1,
      show (1 / exampleOmega) * ∫ t in (0 : ℝ)..exampleOmega, max 0 (exampleB t) =
        2 / 3 + Real.sqrt 3 / Real.pi from bbarPlus_example] at h4
    refine ⟨?_, h4.2⟩
    have hσ := sigma_bounds
    have hpow_le : (-((-1 : ℝ) + 0) / 9) ^ (1 / (1 - (2 / 5 : ℝ))) ≤ 1 / 9 := by
      have h1 := Real.rpow_le_rpow_of_exponent_ge' (x := (1 : ℝ) / 9) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num : (1 : ℝ) ≤ 1 / (1 - (2 / 5 : ℝ)))
      have h_eq : -((-1 : ℝ) + 0) / 9 = 1 / 9 := by ring
      rw [h_eq]
      linarith [Real.rpow_one ((1 : ℝ) / 9)]
    have hσ_pos : 0 < ODE.periodicConeSigma exampleOmega 0 (fun t ↦ exampleQ t / (2 / 5)) := by
      rw [← transformExp_exampleRho1]; linarith [hσ.1]
    have hinv_pos : 0 < 1 / ODE.periodicConeSigma exampleOmega 0 (fun t ↦ exampleQ t / (2 / 5)) :=
      one_div_pos.mpr hσ_pos
    have h1 : (1 / ODE.periodicConeSigma exampleOmega 0 (fun t ↦ exampleQ t / (2 / 5))) *
          (-((-1 : ℝ) + 0) / 9) ^ (1 / (1 - (2 / 5 : ℝ))) ≤
        (1 / ODE.periodicConeSigma exampleOmega 0 (fun t ↦ exampleQ t / (2 / 5))) * (1 / 9) :=
      mul_le_mul_of_nonneg_left hpow_le hinv_pos.le
    have h2 : (1 / ODE.periodicConeSigma exampleOmega 0 (fun t ↦ exampleQ t / (2 / 5))) *
        (1 / 9) < 1 := by
      rw [one_div_mul_eq_div, div_lt_one hσ_pos, ← transformExp_exampleRho1]
      linarith [hσ.1]
    exact h1.trans_lt h2
  obtain ⟨x, hper, hc2, hpos, heq⟩ := remark_chengCui2021_special_case exampleOmega_pos
    (by rw [exampleRho1_def]; norm_num) exampleXi_pos exampleXi_lt_pi_div_exampleOmega
    continuous_exampleB periodic_exampleB continuous_exampleE periodic_exampleE exampleE_pos hH2
    (Or.inr ⟨hb_neg, 1, one_pos, hH4⟩)
  rw [constUndampedCoeff_exampleRho1_exampleXi] at heq
  exact ⟨x, hper, hc2, hpos, heq⟩

end Papers.arxiv_2204_03908

end

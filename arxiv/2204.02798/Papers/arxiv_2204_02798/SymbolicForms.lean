module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Vanderbei, "Flat Map of a Sphere via
   Stress Minimization", arXiv:2204.02798 (v1), https://arxiv.org/abs/2204.02798. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Papers.arxiv_2204_02798.DifferentialEquation

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Equivalent Symbolic Forms of the Optimal Radial Profile

This module formalizes the "Two Final Notes" section of Vanderbei (`arXiv:2204.02798v1`),
proving that the closed-form optimal radial flattening profile
`f*(θ) = (2 log 2 - (cos θ + 1) log (cos θ + 1)) / sin θ` agrees identically with the two
symbolic closed forms produced by computer algebra systems:

1. The Mathematica trigonometric form
   `log(2) tan(θ / 2) - 2 cot(θ / 2) log(cos(θ / 2))`.
2. The Matlab complex-logarithm form
   `-(log(cos(θ) / 4 + 1 / 4) + 2 log(exp(i θ) + 1) cos(θ) - log(2) cos(θ) - θ cos(θ) i) / sin(θ)`.

## Main declarations

* `Papers.arxiv_2204_02798.mathematicaProfile`: Mathematica trigonometric closed form.
* `Papers.arxiv_2204_02798.optimalProfile_eq_mathematicaProfile`,
  `Papers.arxiv_2204_02798.contDiffOn_top_mathematicaProfile_Ioc`,
  `Papers.arxiv_2204_02798.continuousOn_mathematicaProfile_Ioc`,
  `Papers.arxiv_2204_02798.tendsto_mathematicaProfile_nhdsWithin_zero`, and
  `Papers.arxiv_2204_02798.mathematicaProfile_half_pi`:
  agreement of `optimalProfile` with `mathematicaProfile` on `(0, π / 2]`, `C^∞` smoothness
  and continuity on `(0, π / 2]`, genuine analytic right-hand limit `0` as `θ → 0⁺`, and
  equator evaluation.
* `Papers.arxiv_2204_02798.matlabComplexProfile`: Matlab complex-logarithm closed form.
* `Papers.arxiv_2204_02798.optimalProfile_eq_matlabComplexProfile`,
  `Papers.arxiv_2204_02798.optimalProfile_eq_matlabComplexProfile_re`,
  `Papers.arxiv_2204_02798.contDiffOn_top_matlabComplexProfile_Ioc`,
  `Papers.arxiv_2204_02798.continuousOn_matlabComplexProfile_Ioc`,
  `Papers.arxiv_2204_02798.tendsto_matlabComplexProfile_nhdsWithin_zero`, and
  `Papers.arxiv_2204_02798.matlabComplexProfile_half_pi`:
  exact complex-valued and real-part agreement on `(0, π / 2]`, `C^∞` smoothness and
  continuity on `(0, π / 2]`, genuine analytic right-hand limit `0` as `θ → 0⁺`, and equator
  evaluation.

## Source correspondence

* `MinStressFlatMap.tex` (Subsection *Two Final Notes*, lines 887–945).
-/

public section

namespace Papers.arxiv_2204_02798

open Filter Set

/-! ### 1. Half-Angle Trigonometric and Logarithmic Identities -/

/-- Double-angle sine expansion `sin θ = 2 sin(θ / 2) cos(θ / 2)`. -/
theorem sin_eq_two_mul_sin_half_mul_cos_half (θ : ℝ) :
    Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
  have h := Real.sin_two_mul (θ / 2)
  have h2 : 2 * (θ / 2) = θ := by ring
  rwa [h2] at h

/-- Half-angle cosine identity `cos θ + 1 = 2 cos^2(θ / 2)`. -/
theorem cos_add_one_eq_two_mul_cos_half_sq (θ : ℝ) :
    Real.cos θ + 1 = 2 * Real.cos (θ / 2) ^ 2 := by
  have h := Real.cos_two_mul (θ / 2)
  have h2 : 2 * (θ / 2) = θ := by ring
  rw [h2] at h
  linarith [Real.sin_sq_add_cos_sq (θ / 2)]

/-- On `(0, π / 2]`, `sin(θ / 2)` is strictly positive. -/
theorem sin_half_pos_of_mem_Ioc {θ : ℝ} (hθ : θ ∈ Ioc 0 (Real.pi / 2)) :
    0 < Real.sin (θ / 2) := by
  rcases hθ with ⟨hlo, hhi⟩
  exact Real.sin_pos_of_pos_of_lt_pi (half_pos hlo) (by linarith [Real.pi_pos])

/-- On `(0, π / 2]`, `cos(θ / 2)` is strictly positive. -/
theorem cos_half_pos_of_mem_Ioc {θ : ℝ} (hθ : θ ∈ Ioc 0 (Real.pi / 2)) :
    0 < Real.cos (θ / 2) := by
  rcases hθ with ⟨hlo, hhi⟩
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- On `(0, π / 2]`, `sin θ` is strictly positive. -/
theorem sin_pos_of_mem_Ioc {θ : ℝ} (hθ : θ ∈ Ioc 0 (Real.pi / 2)) :
    0 < Real.sin θ := by
  rcases hθ with ⟨hlo, hhi⟩
  exact sin_pos_of_mem_northernInterval_of_ne_zero
    (mem_northernInterval.mpr ⟨le_of_lt hlo, hhi⟩) (ne_of_gt hlo)

/-- On `(0, π / 2]`, `cos θ + 1` is strictly positive. -/
theorem cos_add_one_pos_of_mem_Ioc {θ : ℝ} (hθ : θ ∈ Ioc 0 (Real.pi / 2)) :
    0 < Real.cos θ + 1 := by
  rw [cos_add_one_eq_two_mul_cos_half_sq]
  have hc := cos_half_pos_of_mem_Ioc hθ
  positivity

/-- Half-angle logarithm identity `log(cos θ + 1) = log 2 + 2 log(cos(θ / 2))` on `(0, π / 2]`. -/
theorem log_cos_add_one_eq {θ : ℝ} (hθ : θ ∈ Ioc 0 (Real.pi / 2)) :
    Real.log (Real.cos θ + 1) = Real.log 2 + 2 * Real.log (Real.cos (θ / 2)) := by
  have hc_ne : Real.cos (θ / 2) ≠ 0 := ne_of_gt (cos_half_pos_of_mem_Ioc hθ)
  rw [cos_add_one_eq_two_mul_cos_half_sq,
    Real.log_mul two_ne_zero (pow_ne_zero 2 hc_ne), Real.log_pow]
  ring

private theorem Ioc_subset_northernInterval : Ioc 0 (Real.pi / 2) ⊆ northernInterval := by
  rw [northernInterval_def]
  exact Ioc_subset_Icc_self

/-! ### 2. Mathematica Trigonometric Closed Form -/

/-- The trigonometric closed form produced by Mathematica for the optimal radial profile:
`log(2) tan(θ / 2) - 2 cot(θ / 2) log(cos(θ / 2))`. -/
noncomputable def mathematicaProfile (θ : ℝ) : ℝ :=
  Real.log 2 * Real.tan (θ / 2) - 2 * (Real.tan (θ / 2))⁻¹ * Real.log (Real.cos (θ / 2))

theorem mathematicaProfile_def (θ : ℝ) :
    mathematicaProfile θ =
      Real.log 2 * Real.tan (θ / 2) - 2 * (Real.tan (θ / 2))⁻¹ * Real.log (Real.cos (θ / 2)) := by
  unfold mathematicaProfile; rfl

@[simp, grind =]
theorem mathematicaProfile_apply (θ : ℝ) :
    mathematicaProfile θ =
      Real.log 2 * Real.tan (θ / 2) - 2 * (Real.tan (θ / 2))⁻¹ * Real.log (Real.cos (θ / 2)) :=
  mathematicaProfile_def θ

/-- On `(0, π / 2]`, `optimalProfile θ` equals the Mathematica trigonometric form
`log(2) tan(θ / 2) - 2 cot(θ / 2) log(cos(θ / 2))`. -/
theorem optimalProfile_eq_mathematicaProfile {θ : ℝ} (hθ : θ ∈ Ioc 0 (Real.pi / 2)) :
    optimalProfile θ = mathematicaProfile θ := by
  have hθ_ne : θ ≠ 0 := ne_of_gt hθ.1
  have hs_ne : Real.sin (θ / 2) ≠ 0 := ne_of_gt (sin_half_pos_of_mem_Ioc hθ)
  have hc_ne : Real.cos (θ / 2) ≠ 0 := ne_of_gt (cos_half_pos_of_mem_Ioc hθ)
  rw [optimalProfile_of_ne_zero hθ_ne, optimalAuxG_def, mathematicaProfile_def,
    Real.tan_eq_sin_div_cos, inv_div,
    log_cos_add_one_eq hθ, cos_add_one_eq_two_mul_cos_half_sq,
    sin_eq_two_mul_sin_half_mul_cos_half]
  have hsin2 : Real.sin (θ / 2) ^ 2 = 1 - Real.cos (θ / 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  field_simp [hs_ne, hc_ne]
  rw [hsin2]
  ring

/-- The Mathematica trigonometric form `mathematicaProfile` is `C^∞` on `(0, π / 2]`. -/
theorem contDiffOn_top_mathematicaProfile_Ioc :
    ContDiffOn ℝ ⊤ mathematicaProfile (Ioc 0 (Real.pi / 2)) :=
  (contDiffOn_top_optimalProfile.mono Ioc_subset_northernInterval).congr fun _ hθ =>
    (optimalProfile_eq_mathematicaProfile hθ).symm

/-- The Mathematica trigonometric form `mathematicaProfile` is continuous on `(0, π / 2]`. -/
theorem continuousOn_mathematicaProfile_Ioc :
    ContinuousOn mathematicaProfile (Ioc 0 (Real.pi / 2)) :=
  contDiffOn_top_mathematicaProfile_Ioc.continuousOn

/-- Genuine analytic right-hand limit at the north pole: `mathematicaProfile θ → 0` as `θ → 0⁺`. -/
theorem tendsto_mathematicaProfile_nhdsWithin_zero :
    Tendsto mathematicaProfile (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hlim : Tendsto optimalProfile (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hcont : Tendsto optimalProfile (nhds 0) (nhds 0) := by
      simpa only [optimalProfile_zero] using hasDerivAt_optimalProfile_zero.continuousAt.tendsto
    exact hcont.mono_left nhdsWithin_le_nhds
  have heq : optimalProfile =ᶠ[nhdsWithin 0 (Ioi 0)] mathematicaProfile :=
    Filter.eventually_of_mem (Ioc_mem_nhdsGT zero_lt_half_pi) fun _ hθ =>
      optimalProfile_eq_mathematicaProfile hθ
  exact hlim.congr' heq

/-- Equator evaluation `mathematicaProfile (π / 2) = 2 log 2`. -/
theorem mathematicaProfile_half_pi : mathematicaProfile (Real.pi / 2) = 2 * Real.log 2 := by
  rw [← optimalProfile_eq_mathematicaProfile ⟨zero_lt_half_pi, le_rfl⟩, optimalProfile_half_pi]

/-! ### 3. Matlab Complex-Logarithm Closed Form -/

/-- The complex-logarithmic closed form produced by Matlab for the optimal radial profile:
`-(log(cos(θ) / 4 + 1 / 4) + 2 log(exp(i θ) + 1) cos(θ) - log(2) cos(θ) - θ cos(θ) i) / sin(θ)`. -/
noncomputable def matlabComplexProfile (θ : ℝ) : ℂ :=
  -(Complex.log ((Real.cos θ : ℂ) / 4 + 1 / 4) +
      2 * Complex.log (Complex.exp ((θ : ℂ) * Complex.I) + 1) * (Real.cos θ : ℂ) -
      (Real.log 2 : ℂ) * (Real.cos θ : ℂ) -
      (θ : ℂ) * (Real.cos θ : ℂ) * Complex.I) /
    (Real.sin θ : ℂ)

theorem matlabComplexProfile_def (θ : ℝ) :
    matlabComplexProfile θ =
      -(Complex.log ((Real.cos θ : ℂ) / 4 + 1 / 4) +
          2 * Complex.log (Complex.exp ((θ : ℂ) * Complex.I) + 1) * (Real.cos θ : ℂ) -
          (Real.log 2 : ℂ) * (Real.cos θ : ℂ) -
          (θ : ℂ) * (Real.cos θ : ℂ) * Complex.I) /
        (Real.sin θ : ℂ) := by
  unfold matlabComplexProfile; rfl

@[simp, grind =]
theorem matlabComplexProfile_apply (θ : ℝ) :
    matlabComplexProfile θ =
      -(Complex.log ((Real.cos θ : ℂ) / 4 + 1 / 4) +
          2 * Complex.log (Complex.exp ((θ : ℂ) * Complex.I) + 1) * (Real.cos θ : ℂ) -
          (Real.log 2 : ℂ) * (Real.cos θ : ℂ) -
          (θ : ℂ) * (Real.cos θ : ℂ) * Complex.I) /
        (Real.sin θ : ℂ) :=
  matlabComplexProfile_def θ

/-- Half-angle Euler factorization `exp(i θ) + 1 = 2 cos(θ / 2) exp(i θ / 2)`. -/
theorem exp_mul_I_add_one_eq (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) + 1 =
      ((2 * Real.cos (θ / 2) : ℝ) : ℂ) * Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hcos := cos_add_one_eq_two_mul_cos_half_sq θ
  have hsin := sin_eq_two_mul_sin_half_mul_cos_half θ
  have hre : (Real.cos θ + 1 : ℝ) = 2 * Real.cos (θ / 2) * Real.cos (θ / 2) := by
    linarith [sq (Real.cos (θ / 2))]
  calc
    (((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) + 1)
      = ((Real.cos θ + 1 : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
    _ = ((2 * Real.cos (θ / 2) * Real.cos (θ / 2) : ℝ) : ℂ) +
          ((2 * Real.sin (θ / 2) * Real.cos (θ / 2) : ℝ) : ℂ) * Complex.I := by
          rw [hre, hsin]
    _ = ((2 * Real.cos (θ / 2) : ℝ) : ℂ) *
          (((Real.cos (θ / 2) : ℝ) : ℂ) + ((Real.sin (θ / 2) : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring

/-- Principal complex logarithm `log(exp(i θ) + 1) = log(2 cos(θ / 2)) + (θ / 2) i` for
`θ ∈ (0, π / 2]`. -/
theorem log_exp_mul_I_add_one {θ : ℝ} (hθ : θ ∈ Ioc 0 (Real.pi / 2)) :
    Complex.log (Complex.exp ((θ : ℂ) * Complex.I) + 1) =
      ((Real.log (2 * Real.cos (θ / 2)) : ℝ) : ℂ) + ((θ / 2 : ℝ) : ℂ) * Complex.I := by
  have hr : 0 < 2 * Real.cos (θ / 2) := mul_pos two_pos (cos_half_pos_of_mem_Ioc hθ)
  rw [exp_mul_I_add_one_eq, Complex.log_ofReal_mul hr (Complex.exp_ne_zero _)]
  have him_lo : -Real.pi < (((θ / 2 : ℝ) : ℂ) * Complex.I).im := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
    linarith [hθ.1, Real.pi_pos]
  have him_hi : (((θ / 2 : ℝ) : ℂ) * Complex.I).im ≤ Real.pi := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
    linarith [hθ.2, Real.pi_pos]
  rw [Complex.log_exp him_lo him_hi]

/-- Principal complex logarithm `log(cos(θ) / 4 + 1 / 4) = log(cos(θ) + 1) - 2 log 2` for
`θ ∈ (0, π / 2]`. -/
theorem log_cos_div_four_add_quarter {θ : ℝ} (hθ : θ ∈ Ioc 0 (Real.pi / 2)) :
    Complex.log ((Real.cos θ : ℂ) / 4 + 1 / 4) =
      ((Real.log (Real.cos θ + 1) - 2 * Real.log 2 : ℝ) : ℂ) := by
  have hcast : ((Real.cos θ : ℂ) / 4 + 1 / 4) = (((Real.cos θ + 1) / 4 : ℝ) : ℂ) := by
    push_cast; ring
  have hpos : 0 < Real.cos θ + 1 := cos_add_one_pos_of_mem_Ioc hθ
  rw [hcast, ← Complex.ofReal_log (by positivity),
    Real.log_div (ne_of_gt hpos) (by norm_num)]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    ring
  rw [hlog4]

/-- On `(0, π / 2]`, the complex embedding `(optimalProfile θ : ℂ)` equals the Matlab
complex-logarithm formula `matlabComplexProfile θ`. -/
theorem optimalProfile_eq_matlabComplexProfile {θ : ℝ} (hθ : θ ∈ Ioc 0 (Real.pi / 2)) :
    (optimalProfile θ : ℂ) = matlabComplexProfile θ := by
  have hθ_ne : θ ≠ 0 := ne_of_gt hθ.1
  have hsin_ne : (Real.sin θ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (sin_pos_of_mem_Ioc hθ))
  have hc_ne : Real.cos (θ / 2) ≠ 0 := ne_of_gt (cos_half_pos_of_mem_Ioc hθ)
  have hlog_half : 2 * Real.log (2 * Real.cos (θ / 2)) - Real.log 2 =
      Real.log (Real.cos θ + 1) := by
    rw [Real.log_mul two_ne_zero hc_ne, log_cos_add_one_eq hθ]
    ring
  rw [optimalProfile_of_ne_zero hθ_ne, optimalAuxG_def, matlabComplexProfile_def,
    log_cos_div_four_add_quarter hθ, log_exp_mul_I_add_one hθ]
  have hnum :
      -(((Real.log (Real.cos θ + 1) - 2 * Real.log 2 : ℝ) : ℂ) +
          2 * (((Real.log (2 * Real.cos (θ / 2)) : ℝ) : ℂ) + ((θ / 2 : ℝ) : ℂ) * Complex.I) *
            (Real.cos θ : ℂ) -
          (Real.log 2 : ℂ) * (Real.cos θ : ℂ) -
          (θ : ℂ) * (Real.cos θ : ℂ) * Complex.I) =
      ((2 * Real.log 2 - (Real.cos θ + 1) * Real.log (Real.cos θ + 1) : ℝ) : ℂ) := by
    calc
      -(((Real.log (Real.cos θ + 1) - 2 * Real.log 2 : ℝ) : ℂ) +
          2 * (((Real.log (2 * Real.cos (θ / 2)) : ℝ) : ℂ) + ((θ / 2 : ℝ) : ℂ) * Complex.I) *
            (Real.cos θ : ℂ) -
          (Real.log 2 : ℂ) * (Real.cos θ : ℂ) -
          (θ : ℂ) * (Real.cos θ : ℂ) * Complex.I)
        = ((2 * Real.log 2 - Real.log (Real.cos θ + 1) -
              (2 * Real.log (2 * Real.cos (θ / 2)) - Real.log 2) * Real.cos θ : ℝ) : ℂ) -
            ((2 * (θ / 2) * Real.cos θ - θ * Real.cos θ : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
      _ = ((2 * Real.log 2 - (Real.cos θ + 1) * Real.log (Real.cos θ + 1) : ℝ) : ℂ) := by
            rw [hlog_half]
            have him_zero : (2 * (θ / 2) * Real.cos θ - θ * Real.cos θ : ℝ) = 0 := by ring
            rw [him_zero]
            push_cast
            ring
  rw [hnum, ← Complex.ofReal_div]

/-- On `(0, π / 2]`, `optimalProfile θ` equals the real part of `matlabComplexProfile θ`. -/
theorem optimalProfile_eq_matlabComplexProfile_re {θ : ℝ} (hθ : θ ∈ Ioc 0 (Real.pi / 2)) :
    optimalProfile θ = (matlabComplexProfile θ).re := by
  rw [← optimalProfile_eq_matlabComplexProfile hθ, Complex.ofReal_re]

/-- On `(0, π / 2]`, the imaginary part of `matlabComplexProfile θ` vanishes identically. -/
theorem matlabComplexProfile_im_eq_zero {θ : ℝ} (hθ : θ ∈ Ioc 0 (Real.pi / 2)) :
    (matlabComplexProfile θ).im = 0 := by
  rw [← optimalProfile_eq_matlabComplexProfile hθ, Complex.ofReal_im]

/-- The Matlab complex-logarithm form `matlabComplexProfile` is `C^∞` on `(0, π / 2]`. -/
theorem contDiffOn_top_matlabComplexProfile_Ioc :
    ContDiffOn ℝ ⊤ matlabComplexProfile (Ioc 0 (Real.pi / 2)) :=
  (Complex.ofRealCLM.contDiff.comp_contDiffOn
    (contDiffOn_top_optimalProfile.mono Ioc_subset_northernInterval)).congr fun _ hθ =>
      (optimalProfile_eq_matlabComplexProfile hθ).symm

/-- The Matlab complex-logarithm form `matlabComplexProfile` is continuous on `(0, π / 2]`. -/
theorem continuousOn_matlabComplexProfile_Ioc :
    ContinuousOn matlabComplexProfile (Ioc 0 (Real.pi / 2)) :=
  contDiffOn_top_matlabComplexProfile_Ioc.continuousOn

/-- Genuine analytic right-hand limit at the north pole: `matlabComplexProfile θ → 0` as
`θ → 0⁺`. -/
theorem tendsto_matlabComplexProfile_nhdsWithin_zero :
    Tendsto matlabComplexProfile (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hreal : Tendsto optimalProfile (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hcont : Tendsto optimalProfile (nhds 0) (nhds 0) := by
      simpa only [optimalProfile_zero] using hasDerivAt_optimalProfile_zero.continuousAt.tendsto
    exact hcont.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun θ : ℝ => (optimalProfile θ : ℂ)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hofReal : Tendsto (fun x : ℝ => (x : ℂ)) (nhds 0) (nhds (0 : ℂ)) := by
      simpa only [Complex.ofReal_zero] using Complex.continuous_ofReal.tendsto 0
    exact hofReal.comp hreal
  have heq : (fun θ : ℝ => (optimalProfile θ : ℂ)) =ᶠ[nhdsWithin 0 (Ioi 0)] matlabComplexProfile :=
    Filter.eventually_of_mem (Ioc_mem_nhdsGT zero_lt_half_pi) fun _ hθ =>
      optimalProfile_eq_matlabComplexProfile hθ
  exact hlim.congr' heq

/-- Equator evaluation `matlabComplexProfile (π / 2) = 2 log 2`. -/
theorem matlabComplexProfile_half_pi :
    matlabComplexProfile (Real.pi / 2) = ((2 * Real.log 2 : ℝ) : ℂ) := by
  rw [← optimalProfile_eq_matlabComplexProfile ⟨zero_lt_half_pi, le_rfl⟩, optimalProfile_half_pi]

end Papers.arxiv_2204_02798

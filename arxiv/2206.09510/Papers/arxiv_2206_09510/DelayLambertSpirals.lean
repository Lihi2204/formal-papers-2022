module

/- Source paper attribution (adapted work):
Title: Caustics of light rays and Euler's angle of inclination
Authors: Sergiy Koshkin and Ivan Rocha
Source: arXiv:2206.09510 (v1) (https://arxiv.org/abs/2206.09510; published 2022-06-19;
  PUMP Journal of Undergraduate Research, 3 (2020) 205-225)
Copyright: Copyright © 2020, 2022 Sergiy Koshkin and Ivan Rocha (retained under CC BY 4.0)
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/ (legalcode:
  https://creativecommons.org/licenses/by/4.0/legalcode)
Warranty disclaimer: Provided as-is without warranties of any kind (see CC BY 4.0 Section 5).
Modifications: This Lean 4 file is an AI-generated formalization adapted from the source preprint.
Non-endorsement: The authors and licensors do not endorse this adapted work or its maintainers. -/

public import PaperLib.Analysis.SpecialFunctions.LambertWBranches
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2206_09510.SkewEvolutes

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Delay Skew-Evolutes, Lambert Characteristic Roots, and Puiseux Spirals

Formalization of Sections 3.3–3.4 (Eq. (14), Corollary 3, Eq. (15), and the Puiseux
cuspidal spiral analysis at ll. 293–338) of Sergiy Koshkin and Ivan Rocha,
*Caustics of light rays and Euler's angle of inclination* (`arXiv:2206.09510v1`), on
`EuclideanSpace ℝ (Fin 2)` under standard Lean axioms.

## Source correspondence (`main.tex`, ll. 293–338)

- Eq. (14) (ll. 295–302): `delayCharEq_iff_lambertEq`, `delayCharEqReal_iff_lambertEq`,
  `delayCharRealRoots_classification`, `exists_strictMono_delayCharComplexRoots`.
- Corollary 3, Eq. (15) (ll. 303–309): `isDelaySkewSol_exp_of_charEq`,
  `isDelaySkewSol_exp_cos_of_charEq`, `isDelaySkewSol_exp_sin_of_charEq`,
  `isDelaySkewSol_finset_sum`, `isDelaySkewSol_tsum_modes`,
  `isDelaySkewSol_tsum_modes_of_tendstoUniformlyOn`, `isDelaySkewSol_tsum`,
  `isDelaySkewSol_tsum_of_bound`.
- Puiseux cuspidal spirals (ll. 334–337): `puiseuxSpiralRadius` (periodicity, cusps, caustic
  similarity), `puiseuxSpiralCurve` (`isInclinationParam_puiseuxSpiralCurve`, cusp norm/step,
  logarithmic-spiral locus, constant tangent–radius angle, radius extremality for
  `c^2 + γ^2 > 1` / `< 1`, and orthogonal/collinear boundary behavior for `c^2 + γ^2 = 1`).
- Concrete witnesses: `isDelaySkewSol_lambertW_one`, `exists_infiniteSeries_isDelaySkewSol_one`,
  `isDelaySkewSol_puiseuxSpiral_witness`, `puiseuxSpiralCurve_boundary_collinear_witness`.
-/

public section

open Filter Topology EuclideanGeometry
open scoped Real InnerProductSpace

namespace Papers.arxiv_2206_09510

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Private Calculus Helpers -/

private lemma hasDerivAt_exp_const_mul (c θ : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (c * t)) (c * Real.exp (c * θ)) θ := by
  convert (Real.hasDerivAt_exp (c * θ)).comp θ ((hasDerivAt_id θ).const_mul c) using 1
  · ext t; simp
  · ring

private lemma hasDerivAt_exp_cos (ξ η θ : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (ξ * t) * Real.cos (η * t))
      (Real.exp (ξ * θ) * (ξ * Real.cos (η * θ) - η * Real.sin (η * θ))) θ := by
  have hcos : HasDerivAt (fun t ↦ Real.cos (η * t)) (-Real.sin (η * θ) * η) θ := by
    convert (Real.hasDerivAt_cos (η * θ)).comp θ ((hasDerivAt_id θ).const_mul η) using 1
    · ext t; simp
    · ring
  convert (hasDerivAt_exp_const_mul ξ θ).mul hcos using 1; ring

private lemma hasDerivAt_exp_sin (ξ η θ : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (ξ * t) * Real.sin (η * t))
      (Real.exp (ξ * θ) * (ξ * Real.sin (η * θ) + η * Real.cos (η * θ))) θ := by
  have hsin : HasDerivAt (fun t ↦ Real.sin (η * t)) (Real.cos (η * θ) * η) θ := by
    convert (Real.hasDerivAt_sin (η * θ)).comp θ ((hasDerivAt_id θ).const_mul η) using 1
    · ext t; simp
    · ring
  convert (hasDerivAt_exp_const_mul ξ θ).mul hsin using 1; ring

/-! ### Section 1: Delay Characteristic Lambert Equation (Eq. (14)) -/

section DelayLambert

/-- Equivalence between `(λ + tan φ₀) * exp (α * λ) = a / cos φ₀` and the Lambert `W`
equation `(α * (λ + tan φ₀)) * exp (α * (λ + tan φ₀)) = (α * a / cos φ₀) * exp (α * tan φ₀)`. -/
theorem delayCharEq_iff_lambertEq {φ₀ a α : ℝ} (hα : α ≠ 0) (lam : ℂ) :
    (lam + (Real.tan φ₀ : ℂ)) * Complex.exp ((α : ℂ) * lam) = ((a / Real.cos φ₀ : ℝ) : ℂ) ↔
      ((α : ℂ) * (lam + (Real.tan φ₀ : ℂ))) *
          Complex.exp ((α : ℂ) * (lam + (Real.tan φ₀ : ℂ))) =
        (((α * a / Real.cos φ₀) * Real.exp (α * Real.tan φ₀) : ℝ) : ℂ) := by
  have hfac : (α : ℂ) * Complex.exp ((α * Real.tan φ₀ : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hα) (Complex.exp_ne_zero _)
  have hexp : Complex.exp ((α : ℂ) * (lam + (Real.tan φ₀ : ℂ))) =
      Complex.exp ((α : ℂ) * lam) * Complex.exp ((α * Real.tan φ₀ : ℝ) : ℂ) := by
    rw [← Complex.exp_add]; congr 1; simp only [Complex.ofReal_mul, mul_add]
  rw [show ((α : ℂ) * (lam + (Real.tan φ₀ : ℂ))) *
        Complex.exp ((α : ℂ) * (lam + (Real.tan φ₀ : ℂ))) =
      ((α : ℂ) * Complex.exp ((α * Real.tan φ₀ : ℝ) : ℂ)) *
        ((lam + (Real.tan φ₀ : ℂ)) * Complex.exp ((α : ℂ) * lam)) by rw [hexp]; ring,
    show (((α * a / Real.cos φ₀) * Real.exp (α * Real.tan φ₀) : ℝ) : ℂ) =
      ((α : ℂ) * Complex.exp ((α * Real.tan φ₀ : ℝ) : ℂ)) * ((a / Real.cos φ₀ : ℝ) : ℂ) by
      simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_exp]; ring,
    mul_right_inj' hfac]

/-- Real specialization of `delayCharEq_iff_lambertEq`. -/
theorem delayCharEqReal_iff_lambertEq {φ₀ a α : ℝ} (hα : α ≠ 0) (lam : ℝ) :
    (lam + Real.tan φ₀) * Real.exp (α * lam) = a / Real.cos φ₀ ↔
      (α * (lam + Real.tan φ₀)) * Real.exp (α * (lam + Real.tan φ₀)) =
        (α * a / Real.cos φ₀) * Real.exp (α * Real.tan φ₀) := by
  have hc := delayCharEq_iff_lambertEq (φ₀ := φ₀) (a := a) hα (lam : ℂ)
  rw [← Complex.ofReal_inj,
    show (((lam + Real.tan φ₀) * Real.exp (α * lam) : ℝ) : ℂ) =
      ((lam : ℂ) + (Real.tan φ₀ : ℂ)) * Complex.exp ((α : ℂ) * (lam : ℂ)) by
      simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_exp], hc,
    ← show (((α * (lam + Real.tan φ₀)) * Real.exp (α * (lam + Real.tan φ₀)) : ℝ) : ℂ) =
      ((α : ℂ) * ((lam : ℂ) + (Real.tan φ₀ : ℂ))) *
        Complex.exp ((α : ℂ) * ((lam : ℂ) + (Real.tan φ₀ : ℂ))) by
      simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_exp], Complex.ofReal_inj]

/-- **Complete real root classification of the delay characteristic equation** in terms of
`c := (α * a / cos φ₀) * exp (α * tan φ₀)` and `Real.lambertW`, `Real.lambertWNeg`. -/
theorem delayCharRealRoots_classification {φ₀ a α : ℝ} (hα : α ≠ 0) :
    let c : ℝ := (α * a / Real.cos φ₀) * Real.exp (α * Real.tan φ₀)
    (c < -Real.exp (-1) →
      ¬ ∃ lam : ℝ, (lam + Real.tan φ₀) * Real.exp (α * lam) = a / Real.cos φ₀) ∧
    (c = -Real.exp (-1) → ∀ lam : ℝ,
      ((lam + Real.tan φ₀) * Real.exp (α * lam) = a / Real.cos φ₀ ↔
        lam = -1 / α - Real.tan φ₀)) ∧
    (-Real.exp (-1) < c → c < 0 →
      Real.lambertWNeg c / α - Real.tan φ₀ ≠ Real.lambertW c / α - Real.tan φ₀ ∧
      ∀ lam : ℝ, ((lam + Real.tan φ₀) * Real.exp (α * lam) = a / Real.cos φ₀ ↔
        lam = Real.lambertW c / α - Real.tan φ₀ ∨
        lam = Real.lambertWNeg c / α - Real.tan φ₀)) ∧
    (0 ≤ c → ∀ lam : ℝ,
      ((lam + Real.tan φ₀) * Real.exp (α * lam) = a / Real.cos φ₀ ↔
        lam = Real.lambertW c / α - Real.tan φ₀)) := by
  intro c
  have hlin : ∀ lam w : ℝ, α * (lam + Real.tan φ₀) = w ↔ lam = w / α - Real.tan φ₀ :=
    fun lam w ↦ ⟨fun h ↦ by rw [← h, mul_div_cancel_left₀ _ hα]; ring,
      fun h ↦ by rw [h]; field_simp [hα]; ring⟩
  refine ⟨fun hc ⟨lam, hlam⟩ ↦ Real.not_exists_mul_exp_eq_of_lt hc
      ⟨α * (lam + Real.tan φ₀), (delayCharEqReal_iff_lambertEq hα lam).mp hlam⟩,
    fun hc lam ↦ ?_, fun hc1 hc2 ↦ ⟨fun heq ↦ (Real.lambertWNeg_lt_lambertW hc1 hc2).ne
      ((div_left_inj₀ hα).mp (by linarith)), fun lam ↦ ?_⟩, fun hc lam ↦ ?_⟩
  · have hc' : (α * a / Real.cos φ₀) * Real.exp (α * Real.tan φ₀) = -Real.exp (-1) := hc
    rw [delayCharEqReal_iff_lambertEq hα, hc', Real.mul_exp_eq_neg_exp_neg_one_iff, hlin]
  · rw [delayCharEqReal_iff_lambertEq hα,
      Real.mul_exp_eq_iff_of_neg_exp_neg_one_lt hc1 hc2, hlin, hlin]
  · rw [delayCharEqReal_iff_lambertEq hα, Real.mul_exp_eq_iff_of_nonneg hc, hlin]

/-- **Infinite sequence of complex conjugate characteristic roots**: whenever
`cos φ₀ ≠ 0`, `α ≠ 0`, and `a ≠ 0`, there exist `ξ η : ℕ → ℝ` with `0 < η k` and `StrictMono η`
such that `ξ k ± η k * I` solve the delay characteristic equation for every `k : ℕ`. -/
theorem exists_strictMono_delayCharComplexRoots {φ₀ a α : ℝ}
    (hcos : Real.cos φ₀ ≠ 0) (hα : α ≠ 0) (ha : a ≠ 0) :
    ∃ ξ η : ℕ → ℝ, (∀ k, 0 < η k) ∧ StrictMono η ∧
      (∀ k, (((ξ k : ℂ) + (η k : ℂ) * Complex.I) + (Real.tan φ₀ : ℂ)) *
          Complex.exp ((α : ℂ) * ((ξ k : ℂ) + (η k : ℂ) * Complex.I)) =
        ((a / Real.cos φ₀ : ℝ) : ℂ)) ∧
      (∀ k, (((ξ k : ℂ) - (η k : ℂ) * Complex.I) + (Real.tan φ₀ : ℂ)) *
          Complex.exp ((α : ℂ) * ((ξ k : ℂ) - (η k : ℂ) * Complex.I)) =
        ((a / Real.cos φ₀ : ℝ) : ℂ)) := by
  set c : ℝ := (α * a / Real.cos φ₀) * Real.exp (α * Real.tan φ₀)
  have hc : c ≠ 0 := mul_ne_zero (div_ne_zero (mul_ne_zero hα ha) hcos) (Real.exp_ne_zero _)
  obtain ⟨u, v, hv_pos, hv_mono, hplus, hminus⟩ :=
    Complex.exists_strictMono_conjugate_pair_mul_exp_eq hc
  refine ⟨fun k ↦ u k / α - Real.tan φ₀, fun k ↦ v k / |α|,
    fun k ↦ div_pos (hv_pos k) (abs_pos.mpr hα),
    fun _ _ hij ↦ div_lt_div_of_pos_right (hv_mono hij) (abs_pos.mpr hα), fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [delayCharEq_iff_lambertEq hα]
    rcases le_or_gt 0 α with hα_nonneg | hα_neg
    · rw [abs_of_pos (lt_of_le_of_ne hα_nonneg hα.symm)]
      convert hplus k using 2 <;> push_cast <;> [skip; congr 1] <;> field_simp [hα] <;> ring
    · rw [abs_of_neg hα_neg]
      convert hminus k using 2 <;> push_cast <;> [skip; congr 1] <;> field_simp [hα] <;> ring
  · rw [delayCharEq_iff_lambertEq hα]
    rcases le_or_gt 0 α with hα_nonneg | hα_neg
    · rw [abs_of_pos (lt_of_le_of_ne hα_nonneg hα.symm)]
      convert hminus k using 2 <;> push_cast <;> [skip; congr 1] <;> field_simp [hα] <;> ring
    · rw [abs_of_neg hα_neg]
      convert hplus k using 2 <;> push_cast <;> [skip; congr 1] <;> field_simp [hα] <;> ring

end DelayLambert

/-! ### Section 2: Characteristic Mode Superpositions (Corollary 3, Eq. (15)) -/

section DelaySeries

/-- Real exponential mode solution of the delay skew-evolute equation from a real characteristic
root `lam`. -/
theorem isDelaySkewSol_exp_of_charEq {φ₀ a α lam A : ℝ} (hcos : Real.cos φ₀ ≠ 0)
    (hchar : (lam + Real.tan φ₀) * Real.exp (α * lam) = a / Real.cos φ₀) :
    IsDelaySkewSol (fun θ ↦ A * Real.exp (lam * θ)) φ₀ a α := by
  refine isDelaySkewSol_of_hasDerivAt (R' := fun θ ↦ A * (lam * Real.exp (lam * θ)))
    (fun θ ↦ (hasDerivAt_exp_const_mul lam θ).const_mul A) fun θ ↦ ?_
  have hexp_eq : Real.exp (lam * θ) = Real.exp (α * lam) * Real.exp (lam * (θ - α)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.cos φ₀ * (A * (lam * Real.exp (lam * θ))) + Real.sin φ₀ * (A * Real.exp (lam * θ))
      = A * Real.cos φ₀ * ((lam + Real.tan φ₀) * Real.exp (lam * θ)) := by
          rw [Real.tan_eq_sin_div_cos]; field_simp [hcos]
    _ = A * Real.cos φ₀ * (((lam + Real.tan φ₀) * Real.exp (α * lam)) *
          Real.exp (lam * (θ - α))) := by rw [hexp_eq]; ring
    _ = a * (A * Real.exp (lam * (θ - α))) := by rw [hchar]; field_simp [hcos]

private lemma delayComplexMode_re_im {φ₀ a α ξ η : ℝ} (hcos : Real.cos φ₀ ≠ 0)
    (hchar : (((ξ : ℂ) + (η : ℂ) * Complex.I) + (Real.tan φ₀ : ℂ)) *
        Complex.exp ((α : ℂ) * ((ξ : ℂ) + (η : ℂ) * Complex.I)) =
      ((a / Real.cos φ₀ : ℝ) : ℂ)) (θ : ℝ) :
    (Real.cos φ₀ * (Real.exp (ξ * θ) * (ξ * Real.cos (η * θ) - η * Real.sin (η * θ))) +
        Real.sin φ₀ * (Real.exp (ξ * θ) * Real.cos (η * θ)) =
      a * (Real.exp (ξ * (θ - α)) * Real.cos (η * (θ - α)))) ∧
    (Real.cos φ₀ * (Real.exp (ξ * θ) * (ξ * Real.sin (η * θ) + η * Real.cos (η * θ))) +
        Real.sin φ₀ * (Real.exp (ξ * θ) * Real.sin (η * θ)) =
      a * (Real.exp (ξ * (θ - α)) * Real.sin (η * (θ - α)))) := by
  let lam : ℂ := (ξ : ℂ) + (η : ℂ) * Complex.I
  let F : ℝ → ℂ := fun t ↦ Complex.exp (lam * (t : ℂ))
  have hF_eq : ∀ t : ℝ, F t = ((Real.exp (ξ * t) * Real.cos (η * t) : ℝ) : ℂ) +
      ((Real.exp (ξ * t) * Real.sin (η * t) : ℝ) : ℂ) * Complex.I := fun t ↦ by
    have hmul : lam * (t : ℂ) = ((ξ * t : ℝ) : ℂ) + ((η * t : ℝ) : ℂ) * Complex.I := by
      dsimp [lam]; simp only [Complex.ofReal_mul]; ring
    dsimp [F]; rw [hmul, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]; simp only [Complex.ofReal_mul]; ring
  have hF_id : (Real.cos φ₀ : ℂ) * (lam * F θ) + (Real.sin φ₀ : ℂ) * F θ =
      (a : ℂ) * F (θ - α) := by
    have htan : (Real.tan φ₀ : ℂ) = (Real.sin φ₀ : ℂ) / (Real.cos φ₀ : ℂ) := by
      rw [Real.tan_eq_sin_div_cos, Complex.ofReal_div]
    have hexp : F θ = Complex.exp ((α : ℂ) * lam) * F (θ - α) := by
      dsimp [F]; rw [← Complex.exp_add]; congr 1; simp only [Complex.ofReal_sub]; ring
    have hcos_c : (Real.cos φ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos
    calc (Real.cos φ₀ : ℂ) * (lam * F θ) + (Real.sin φ₀ : ℂ) * F θ
        = (Real.cos φ₀ : ℂ) * ((lam + (Real.tan φ₀ : ℂ)) * F θ) := by rw [htan]; field_simp [hcos_c]
      _ = (Real.cos φ₀ : ℂ) *
            (((lam + (Real.tan φ₀ : ℂ)) * Complex.exp ((α : ℂ) * lam)) * F (θ - α)) := by
            rw [hexp]; ring
      _ = (a : ℂ) * F (θ - α) := by rw [hchar, Complex.ofReal_div]; field_simp [hcos_c]
  have hF_re : ∀ t, (F t).re = Real.exp (ξ * t) * Real.cos (η * t) := fun t ↦ by
    rw [hF_eq t]; simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
  have hF_im : ∀ t, (F t).im = Real.exp (ξ * t) * Real.sin (η * t) := fun t ↦ by
    rw [hF_eq t]; simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]
  have hre := congrArg Complex.re hF_id; have him := congrArg Complex.im hF_id
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.add_im, Complex.mul_im, add_zero] at hre him
  rw [show lam.re = ξ by simp [lam], show lam.im = η by simp [lam],
    hF_re θ, hF_im θ, hF_re (θ - α)] at hre
  rw [show lam.re = ξ by simp [lam], show lam.im = η by simp [lam],
    hF_re θ, hF_im θ, hF_im (θ - α)] at him
  exact ⟨by linear_combination hre, by linear_combination him⟩

/-- Cosine oscillatory mode `exp (ξ θ) * cos (η θ)` solving the delay skew-evolute equation. -/
theorem isDelaySkewSol_exp_cos_of_charEq {φ₀ a α ξ η : ℝ} (hcos : Real.cos φ₀ ≠ 0)
    (hchar : (((ξ : ℂ) + (η : ℂ) * Complex.I) + (Real.tan φ₀ : ℂ)) *
        Complex.exp ((α : ℂ) * ((ξ : ℂ) + (η : ℂ) * Complex.I)) =
      ((a / Real.cos φ₀ : ℝ) : ℂ)) :
    IsDelaySkewSol (fun θ ↦ Real.exp (ξ * θ) * Real.cos (η * θ)) φ₀ a α :=
  isDelaySkewSol_of_hasDerivAt (hasDerivAt_exp_cos ξ η)
    fun θ ↦ (delayComplexMode_re_im hcos hchar θ).1

/-- Sine oscillatory mode `exp (ξ θ) * sin (η θ)` solving the delay skew-evolute equation. -/
theorem isDelaySkewSol_exp_sin_of_charEq {φ₀ a α ξ η : ℝ} (hcos : Real.cos φ₀ ≠ 0)
    (hchar : (((ξ : ℂ) + (η : ℂ) * Complex.I) + (Real.tan φ₀ : ℂ)) *
        Complex.exp ((α : ℂ) * ((ξ : ℂ) + (η : ℂ) * Complex.I)) =
      ((a / Real.cos φ₀ : ℝ) : ℂ)) :
    IsDelaySkewSol (fun θ ↦ Real.exp (ξ * θ) * Real.sin (η * θ)) φ₀ a α :=
  isDelaySkewSol_of_hasDerivAt (hasDerivAt_exp_sin ξ η)
    fun θ ↦ (delayComplexMode_re_im hcos hchar θ).2

/-- Finite linear combinations of real exponential and complex oscillatory characteristic modes
solve the delay skew-evolute equation. -/
theorem isDelaySkewSol_finset_sum {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    {φ₀ a α : ℝ} {lam : ι → ℝ} {c : ι → ℝ} {ξ η A B : κ → ℝ} (hcos : Real.cos φ₀ ≠ 0)
    (hreal : ∀ i ∈ s, (lam i + Real.tan φ₀) * Real.exp (α * lam i) = a / Real.cos φ₀)
    (hcomplex : ∀ k ∈ t, (((ξ k : ℂ) + (η k : ℂ) * Complex.I) + (Real.tan φ₀ : ℂ)) *
        Complex.exp ((α : ℂ) * ((ξ k : ℂ) + (η k : ℂ) * Complex.I)) =
      ((a / Real.cos φ₀ : ℝ) : ℂ)) :
    IsDelaySkewSol (fun θ ↦ (∑ i ∈ s, c i * Real.exp (lam i * θ)) +
      ∑ k ∈ t, Real.exp (ξ k * θ) * (A k * Real.cos (η k * θ) + B k * Real.sin (η k * θ)))
      φ₀ a α := by
  refine IsDelaySkewSol.add
    (IsDelaySkewSol.finset_sum s fun i hi ↦ isDelaySkewSol_exp_of_charEq hcos (hreal i hi))
    (IsDelaySkewSol.finset_sum t fun k hk ↦ ?_)
  have hc := (isDelaySkewSol_exp_cos_of_charEq hcos (hcomplex k hk)).smul (A k)
  have hs := (isDelaySkewSol_exp_sin_of_charEq hcos (hcomplex k hk)).smul (B k)
  convert hc.add hs using 1; ext θ; simp only [Pi.add_apply]; ring

/-- Infinite-series superposition of delay skew-evolute solutions under pointwise convergence at
`0` and locally uniform summable derivative bounds on every bounded open interval `(-M, M)`. -/
theorem isDelaySkewSol_tsum_modes {R : ℕ → ℝ → ℝ} {φ₀ a α : ℝ}
    (hsol : ∀ k, IsDelaySkewSol (R k) φ₀ a α)
    (hsum0 : Summable fun k ↦ R k 0)
    (hbound : ∀ M > 0, ∃ u : ℕ → ℝ, Summable u ∧
      ∀ k θ, θ ∈ Set.Ioo (-M) M → ‖deriv (R k) θ‖ ≤ u k) :
    IsDelaySkewSol (fun θ ↦ ∑' k, R k θ) φ₀ a α := by
  have hdiff : ∀ k : ℕ, Differentiable ℝ (R k) := fun k ↦ (isDelaySkewSol_iff.mp (hsol k)).1
  have heq : ∀ k θ, Real.cos φ₀ * deriv (R k) θ + Real.sin φ₀ * R k θ = a * R k (θ - α) :=
    fun k ↦ (isDelaySkewSol_iff.mp (hsol k)).2
  have hderiv : ∀ θ, HasDerivAt (fun t ↦ ∑' k, R k t) (∑' k, deriv (R k) θ) θ := fun θ ↦ by
    obtain ⟨u, hu, hbu⟩ := hbound (|θ| + 1) (by positivity)
    exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
      (fun k t _ ↦ (hdiff k t).hasDerivAt) hbu
      ⟨by linarith [abs_nonneg θ], by linarith [abs_nonneg θ]⟩ hsum0
      ⟨by linarith [neg_le_abs θ], by linarith [le_abs_self θ]⟩
  refine isDelaySkewSol_of_hasDerivAt hderiv fun θ ↦ ?_
  have hs_val : ∀ t : ℝ, Summable fun k ↦ R k t := fun t ↦ by
    obtain ⟨u, hu, hbu⟩ := hbound (|t| + 1) (by positivity)
    exact summable_of_summable_hasDerivAt_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
      (fun k x _ ↦ (hdiff k x).hasDerivAt) hbu
      ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩ hsum0
      ⟨by linarith [neg_le_abs t], by linarith [le_abs_self t]⟩
  have hs_deriv : Summable fun k ↦ deriv (R k) θ := by
    obtain ⟨u, hu, hbu⟩ := hbound (|θ| + 1) (by positivity)
    exact .of_norm_bounded hu fun k ↦ hbu k θ ⟨by linarith [neg_le_abs θ],
      by linarith [le_abs_self θ]⟩
  calc Real.cos φ₀ * (∑' k, deriv (R k) θ) + Real.sin φ₀ * (∑' k, R k θ)
      = (∑' k, Real.cos φ₀ * deriv (R k) θ) + (∑' k, Real.sin φ₀ * R k θ) := by
          rw [(hs_deriv.tsum_mul_left _).symm, ((hs_val θ).tsum_mul_left _).symm]
    _ = ∑' k, (Real.cos φ₀ * deriv (R k) θ + Real.sin φ₀ * R k θ) :=
          ((hs_deriv.mul_left _).tsum_add ((hs_val θ).mul_left _)).symm
    _ = ∑' k, a * R k (θ - α) := tsum_congr fun k ↦ heq k θ
    _ = a * (∑' k, R k (θ - α)) := (hs_val (θ - α)).tsum_mul_left a

/-- Infinite-series superposition of delay skew-evolute solutions when `cos φ₀ ≠ 0` under mere
locally uniform convergence of the partial sums (without separate derivative bounds or pointwise
summability hypotheses, since the delay equation expresses `(R k)'` linearly in `R k`). -/
theorem isDelaySkewSol_tsum_modes_of_tendstoUniformlyOn
    {R : ℕ → ℝ → ℝ} {φ₀ a α : ℝ} (hcos : Real.cos φ₀ ≠ 0)
    (hsol : ∀ k, IsDelaySkewSol (R k) φ₀ a α)
    (hunif : ∀ M > 0, TendstoUniformlyOn
      (fun N θ ↦ ∑ k ∈ Finset.range N, R k θ) (fun θ ↦ ∑' k, R k θ) atTop (Set.Ioo (-M) M)) :
    IsDelaySkewSol (fun θ ↦ ∑' k, R k θ) φ₀ a α := by
  let S : ℕ → ℝ → ℝ := fun N θ ↦ ∑ k ∈ Finset.range N, R k θ
  let f : ℝ → ℝ := fun θ ↦ ∑' k, R k θ
  let S' : ℕ → ℝ → ℝ := fun N θ ↦ (a / Real.cos φ₀) * S N (θ - α) - Real.tan φ₀ * S N θ
  let f' : ℝ → ℝ := fun θ ↦ (a / Real.cos φ₀) * f (θ - α) - Real.tan φ₀ * f θ
  have hS_sol : ∀ N, IsDelaySkewSol (S N) φ₀ a α :=
    fun N ↦ IsDelaySkewSol.finset_sum (Finset.range N) fun k _ ↦ hsol k
  have hS_deriv : ∀ N x, HasDerivAt (S N) (S' N x) x := fun N x ↦ by
    have hdiff := (isDelaySkewSol_iff.mp (hS_sol N)).1 x
    have heq := (isDelaySkewSol_iff.mp (hS_sol N)).2 x
    have hval : deriv (S N) x = S' N x := by
      dsimp [S']
      rw [Real.tan_eq_sin_div_cos]
      field_simp [hcos]
      linarith
    exact hval ▸ hdiff.hasDerivAt
  have hderiv : ∀ θ, HasDerivAt f (f' θ) θ := fun θ ↦ by
    set M : ℝ := |θ| + 1
    set M' : ℝ := M + |α| + 1
    have hM : 0 < M := by positivity
    have hM' : 0 < M' := by positivity
    have hunif_self : TendstoUniformlyOn S f atTop (Set.Ioo (-M) M) :=
      (hunif M' hM').mono fun x hx ↦
        ⟨by linarith [hx.1, abs_nonneg α], by linarith [hx.2, abs_nonneg α]⟩
    have hunif_shift : TendstoUniformlyOn (fun N x ↦ S N (x - α)) (fun x ↦ f (x - α)) atTop
        (Set.Ioo (-M) M) := by
      have hsub : Set.Ioo (-M) M ⊆ (fun x ↦ x - α) ⁻¹' Set.Ioo (-M') M' := fun x hx ↦
        ⟨by linarith [hx.1, le_abs_self α], by linarith [hx.2, neg_abs_le α]⟩
      exact ((hunif M' hM').comp (fun x ↦ x - α)).mono hsub
    have hunif_deriv : TendstoUniformlyOn S' f' atTop (Set.Ioo (-M) M) := by
      have h1 : TendstoUniformlyOn (fun N x ↦ (a / Real.cos φ₀) * S N (x - α))
          (fun x ↦ (a / Real.cos φ₀) * f (x - α)) atTop (Set.Ioo (-M) M) :=
        (uniformContinuous_mul_left' (a / Real.cos φ₀)).comp_tendstoUniformlyOn hunif_shift
      have h2 : TendstoUniformlyOn (fun N x ↦ Real.tan φ₀ * S N x)
          (fun x ↦ Real.tan φ₀ * f x) atTop (Set.Ioo (-M) M) :=
        (uniformContinuous_mul_left' (Real.tan φ₀)).comp_tendstoUniformlyOn hunif_self
      convert h1.sub h2 using 1
    have hpt : ∀ x ∈ Set.Ioo (-M) M, Tendsto (fun N ↦ S N x) atTop (𝓝 (f x)) :=
      fun x hx ↦ hunif_self.tendsto_at hx
    exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hunif_deriv
      (Eventually.of_forall fun N x _ ↦ hS_deriv N x) hpt
      ⟨by linarith [neg_le_abs θ], by linarith [le_abs_self θ]⟩
  refine isDelaySkewSol_of_hasDerivAt hderiv fun θ ↦ ?_
  dsimp [f']
  rw [Real.tan_eq_sin_div_cos]
  field_simp [hcos]
  ring

/-- **Convergent delay-series solution** (Corollary 3, Eq. (15)):
`A₀ exp(λ₀ θ) + A₁ exp(λ₁ θ) + ∑' k, exp(ξ_k θ) * (A_k cos(η_k θ) + B_k sin(η_k θ))` solves
the delay skew-evolute equation under active characteristic roots and locally uniform convergence
of the series (without separate derivative-series bounds or `Summable A`). -/
theorem isDelaySkewSol_tsum {φ₀ a α lam₀ lam₁ A₀ A₁ : ℝ} {ξ η A B : ℕ → ℝ}
    (hcos : Real.cos φ₀ ≠ 0)
    (h₀ : A₀ = 0 ∨ (lam₀ + Real.tan φ₀) * Real.exp (α * lam₀) = a / Real.cos φ₀)
    (h₁ : A₁ = 0 ∨ (lam₁ + Real.tan φ₀) * Real.exp (α * lam₁) = a / Real.cos φ₀)
    (hcomplex : ∀ k, (((ξ k : ℂ) + (η k : ℂ) * Complex.I) + (Real.tan φ₀ : ℂ)) *
        Complex.exp ((α : ℂ) * ((ξ k : ℂ) + (η k : ℂ) * Complex.I)) =
      ((a / Real.cos φ₀ : ℝ) : ℂ))
    (hunif : ∀ M > 0, TendstoUniformlyOn
      (fun N θ ↦ ∑ k ∈ Finset.range N,
        Real.exp (ξ k * θ) * (A k * Real.cos (η k * θ) + B k * Real.sin (η k * θ)))
      (fun θ ↦ ∑' k : ℕ,
        Real.exp (ξ k * θ) * (A k * Real.cos (η k * θ) + B k * Real.sin (η k * θ)))
      atTop (Set.Ioo (-M) M)) :
    IsDelaySkewSol (fun θ ↦ A₀ * Real.exp (lam₀ * θ) + A₁ * Real.exp (lam₁ * θ) +
      ∑' k : ℕ, Real.exp (ξ k * θ) * (A k * Real.cos (η k * θ) + B k * Real.sin (η k * θ)))
      φ₀ a α := by
  have hsol0 : IsDelaySkewSol (fun θ ↦ A₀ * Real.exp (lam₀ * θ)) φ₀ a α := by
    rcases h₀ with rfl | hlam₀ <;> [simp; exact isDelaySkewSol_exp_of_charEq hcos hlam₀]
  have hsol1 : IsDelaySkewSol (fun θ ↦ A₁ * Real.exp (lam₁ * θ)) φ₀ a α := by
    rcases h₁ with rfl | hlam₁ <;> [simp; exact isDelaySkewSol_exp_of_charEq hcos hlam₁]
  let R : ℕ → ℝ → ℝ := fun k θ ↦
    Real.exp (ξ k * θ) * (A k * Real.cos (η k * θ) + B k * Real.sin (η k * θ))
  have hR_sol : ∀ k, IsDelaySkewSol (R k) φ₀ a α := fun k ↦ by
    have hc := (isDelaySkewSol_exp_cos_of_charEq hcos (hcomplex k)).smul (A k)
    have hs := (isDelaySkewSol_exp_sin_of_charEq hcos (hcomplex k)).smul (B k)
    convert hc.add hs using 1; ext θ; simp only [R, Pi.add_apply]; ring
  exact (hsol0.add hsol1).add
    (isDelaySkewSol_tsum_modes_of_tendstoUniformlyOn hcos hR_sol hunif)

/-- Sufficient Weierstrass M-test criterion for `isDelaySkewSol_tsum`: summability of
`exp (|ξ k| * M) * (|A k| + |B k|)` for every `M > 0` implies locally uniform convergence of the
delay series. -/
theorem isDelaySkewSol_tsum_of_bound {φ₀ a α lam₀ lam₁ A₀ A₁ : ℝ} {ξ η A B : ℕ → ℝ}
    (hcos : Real.cos φ₀ ≠ 0)
    (h₀ : A₀ = 0 ∨ (lam₀ + Real.tan φ₀) * Real.exp (α * lam₀) = a / Real.cos φ₀)
    (h₁ : A₁ = 0 ∨ (lam₁ + Real.tan φ₀) * Real.exp (α * lam₁) = a / Real.cos φ₀)
    (hcomplex : ∀ k, (((ξ k : ℂ) + (η k : ℂ) * Complex.I) + (Real.tan φ₀ : ℂ)) *
        Complex.exp ((α : ℂ) * ((ξ k : ℂ) + (η k : ℂ) * Complex.I)) =
      ((a / Real.cos φ₀ : ℝ) : ℂ))
    (hbound : ∀ M > 0, Summable fun k : ℕ ↦ Real.exp (|ξ k| * M) * (|A k| + |B k|)) :
    IsDelaySkewSol (fun θ ↦ A₀ * Real.exp (lam₀ * θ) + A₁ * Real.exp (lam₁ * θ) +
      ∑' k : ℕ, Real.exp (ξ k * θ) * (A k * Real.cos (η k * θ) + B k * Real.sin (η k * θ)))
      φ₀ a α := by
  have hle : ∀ (M : ℝ) (k : ℕ) (θ : ℝ), θ ∈ Set.Ioo (-M) M →
      ‖Real.exp (ξ k * θ) * (A k * Real.cos (η k * θ) + B k * Real.sin (η k * θ))‖ ≤
        Real.exp (|ξ k| * M) * (|A k| + |B k|) := by
    intro M k θ hθ
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (ξ k * θ) ≤ Real.exp (|ξ k| * M) := Real.exp_le_exp.mpr <| by
      calc ξ k * θ ≤ |ξ k * θ| := le_abs_self _
        _ = |ξ k| * |θ| := abs_mul _ _
        _ ≤ |ξ k| * M := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hθ.1.le, hθ.2.le⟩) (abs_nonneg _)
    have htrig : |A k * Real.cos (η k * θ) + B k * Real.sin (η k * θ)| ≤ |A k| + |B k| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      linarith [mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (η k * θ)) (abs_nonneg (A k)),
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (η k * θ)) (abs_nonneg (B k))]
    exact mul_le_mul hexp htrig (abs_nonneg _) (Real.exp_pos _).le
  exact isDelaySkewSol_tsum hcos h₀ h₁ hcomplex fun M hM ↦
    tendstoUniformlyOn_tsum_nat (hbound M hM) (hle M)

end DelaySeries

/-! ### Section 3: Puiseux Cuspidal Spirals and Their Geometry (ll. 334–337) -/

section PuiseuxSpirals

/-- Inclination radius of a **Puiseux cuspidal spiral**: `R(θ) = exp (c * θ) * sin (γ * θ)`. -/
noncomputable def puiseuxSpiralRadius (c γ θ : ℝ) : ℝ := Real.exp (c * θ) * Real.sin (γ * θ)

/-- Definitional unfolding of `puiseuxSpiralRadius`. -/
theorem puiseuxSpiralRadius_def (c γ : ℝ) :
    puiseuxSpiralRadius c γ = fun θ ↦ Real.exp (c * θ) * Real.sin (γ * θ) := by rfl

/-- Pointwise evaluation of `puiseuxSpiralRadius`. -/
@[simp, grind =]
theorem puiseuxSpiralRadius_apply (c γ θ : ℝ) :
    puiseuxSpiralRadius c γ θ = Real.exp (c * θ) * Real.sin (γ * θ) := by rfl

/-- A Puiseux spiral solves the delay skew-evolute equation when `c + γ * I` solves the
characteristic equation. -/
theorem puiseuxSpiralRadius_isDelaySkewSol {φ₀ a α c γ : ℝ} (hcos : Real.cos φ₀ ≠ 0)
    (hchar : (((c : ℂ) + (γ : ℂ) * Complex.I) + (Real.tan φ₀ : ℂ)) *
        Complex.exp ((α : ℂ) * ((c : ℂ) + (γ : ℂ) * Complex.I)) =
      ((a / Real.cos φ₀ : ℝ) : ℂ)) :
    IsDelaySkewSol (puiseuxSpiralRadius c γ) φ₀ a α := by
  simpa only [puiseuxSpiralRadius_def] using isDelaySkewSol_exp_sin_of_charEq hcos hchar

/-- Evolute (`φ₀ = 0`) specialization: `puiseuxSpiralRadius c γ` solves the evolute delay
equation `R'(θ) = a * R(θ - α)` when `(c + γ * I) * exp (α * (c + γ * I)) = a`. -/
theorem puiseuxSpiralRadius_isDelaySkewSol_evolute {a α c γ : ℝ}
    (hchar : ((c : ℂ) + (γ : ℂ) * Complex.I) *
        Complex.exp ((α : ℂ) * ((c : ℂ) + (γ : ℂ) * Complex.I)) = (a : ℂ)) :
    IsDelaySkewSol (puiseuxSpiralRadius c γ) 0 a α := by
  refine puiseuxSpiralRadius_isDelaySkewSol (by norm_num) ?_
  simpa [Real.tan_zero, Real.cos_zero] using hchar

/-- Periodicity of `puiseuxSpiralRadius` up to exponential scaling:
`puiseuxSpiralRadius c γ (θ + 2 * π / γ) = exp (2 * π * c / γ) * puiseuxSpiralRadius c γ θ`. -/
theorem puiseuxSpiralRadius_add_period {c γ : ℝ} (hγ : γ ≠ 0) (θ : ℝ) :
    puiseuxSpiralRadius c γ (θ + 2 * π / γ) =
      Real.exp (2 * π * c / γ) * puiseuxSpiralRadius c γ θ := by
  rw [puiseuxSpiralRadius_apply, puiseuxSpiralRadius_apply,
    show γ * (θ + 2 * π / γ) = γ * θ + 2 * π by field_simp [hγ], Real.sin_add_two_pi,
    show c * (θ + 2 * π / γ) = 2 * π * c / γ + c * θ by ring, Real.exp_add, mul_assoc]

private lemma continuous_puiseuxSpiralRadius (c γ : ℝ) :
    Continuous (puiseuxSpiralRadius c γ) := by
  rw [puiseuxSpiralRadius_def]
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    (Real.continuous_sin.comp (continuous_const.mul continuous_id))

/-- **Puiseux spiral cusps (velocity vanishing)**: at `θ = n * π / γ` (`n : ℤ`, `γ ≠ 0`),
`puiseuxSpiralRadius c γ` vanishes and the reconstructed curve has zero velocity. -/
theorem puiseuxSpiralRadius_cusp_vanish {c γ θ₀ : ℝ} (r₀ : ℝ²) (hγ : γ ≠ 0) (n : ℤ) :
    puiseuxSpiralRadius c γ ((n : ℝ) * π / γ) = 0 ∧
      HasDerivAt (reconstructCurve (puiseuxSpiralRadius c γ) θ₀ r₀) 0 ((n : ℝ) * π / γ) := by
  have hzero : puiseuxSpiralRadius c γ ((n : ℝ) * π / γ) = 0 := by
    rw [puiseuxSpiralRadius_apply, show γ * ((n : ℝ) * π / γ) = (n : ℝ) * π by field_simp [hγ],
      Real.sin_int_mul_pi, mul_zero]
  have hr := (isInclinationParam_iff.mp
    (isInclinationParam_reconstructCurve (continuous_puiseuxSpiralRadius c γ) θ₀ r₀))
    ((n : ℝ) * π / γ)
  rw [hzero, zero_smul] at hr; exact ⟨hzero, hr⟩

/-- **Puiseux spiral cusps (strict sign reversal)**: for `0 < δ < π / |γ|`,
`puiseuxSpiralRadius c γ` strictly changes sign across `θ = n * π / γ`. -/
theorem puiseuxSpiralRadius_cusp_sign_change {c γ : ℝ} (hγ : γ ≠ 0) (n : ℤ) {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < π / |γ|) :
    puiseuxSpiralRadius c γ ((n : ℝ) * π / γ - δ) *
      puiseuxSpiralRadius c γ ((n : ℝ) * π / γ + δ) < 0 := by
  rw [puiseuxSpiralRadius_apply, puiseuxSpiralRadius_apply,
    show γ * ((n : ℝ) * π / γ - δ) = -(γ * δ) + (n : ℝ) * π by field_simp [hγ]; ring,
    show γ * ((n : ℝ) * π / γ + δ) = γ * δ + (n : ℝ) * π by field_simp [hγ]; ring,
    Real.sin_add_int_mul_pi, Real.sin_add_int_mul_pi, Real.sin_neg]
  have habs_lt : |γ| * δ < π := by rwa [mul_comm, ← lt_div_iff₀ (abs_pos.mpr hγ)]
  have hsin_abs_pos : 0 < Real.sin (|γ| * δ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos (abs_pos.mpr hγ) hδ₀) habs_lt
  have hsin_sq_pos : 0 < Real.sin (γ * δ) ^ 2 := by
    rcases le_or_gt 0 γ with hγ_nonneg | hγ_neg
    · rw [abs_of_nonneg hγ_nonneg] at hsin_abs_pos; exact sq_pos_of_pos hsin_abs_pos
    · rw [abs_of_neg hγ_neg, neg_mul, Real.sin_neg] at hsin_abs_pos
      exact sq_pos_of_neg (by linarith)
  have hpow : ((-1 : ℝ) ^ n) ^ (2 : ℕ) = 1 := by
    rw [← zpow_natCast _ 2, ← zpow_mul, mul_comm, zpow_mul]; simp
  set E₁ := Real.exp (c * ((n : ℝ) * π / γ - δ))
  set E₂ := Real.exp (c * ((n : ℝ) * π / γ + δ))
  have hprod : (E₁ * ((-1 : ℝ) ^ n * -Real.sin (γ * δ))) *
      (E₂ * ((-1 : ℝ) ^ n * Real.sin (γ * δ))) = -(E₁ * E₂ * Real.sin (γ * δ) ^ 2) := by
    calc _ = -(E₁ * E₂ * (((-1 : ℝ) ^ n) ^ (2 : ℕ) * Real.sin (γ * δ) ^ 2)) := by ring
      _ = -(E₁ * E₂ * Real.sin (γ * δ) ^ 2) := by rw [hpow, one_mul]
  rw [hprod, neg_lt_zero]
  exact mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) hsin_sq_pos

/-- **Geometric spiral self-similarity of Puiseux spirals**: shifting inclination by `2 * π / γ`
acts on `reconstructCurve` by `planarRot (2 * π / γ)`, scaling `exp (2 * π * c / γ)`, and shift. -/
theorem reconstructCurve_puiseuxSpiralRadius_selfSimilar {c γ θ₀ : ℝ} (r₀ : ℝ²)
    (hγ : γ ≠ 0) :
    ∃ v₀ : ℝ², ∀ θ : ℝ,
      reconstructCurve (puiseuxSpiralRadius c γ) θ₀ r₀ (θ + 2 * π / γ) =
        v₀ + Real.exp (2 * π * c / γ) •
          planarRot (2 * π / γ) (reconstructCurve (puiseuxSpiralRadius c γ) θ₀ r₀ θ) := by
  let r := reconstructCurve (puiseuxSpiralRadius c γ) θ₀ r₀
  have hr := isInclinationParam_iff.mp
    (isInclinationParam_reconstructCurve (continuous_puiseuxSpiralRadius c γ) θ₀ r₀)
  let k : ℝ := Real.exp (2 * π * c / γ)
  let g : ℝ → ℝ² := fun θ ↦ r (θ + 2 * π / γ) - k • planarRot (2 * π / γ) (r θ)
  have hg : ∀ θ, HasDerivAt g 0 θ := fun θ ↦ by
    have harg : HasDerivAt (fun t ↦ t + 2 * π / γ) 1 θ := (hasDerivAt_id θ).add_const _
    have hshift : HasDerivAt (fun t ↦ r (t + 2 * π / γ))
        (puiseuxSpiralRadius c γ (θ + 2 * π / γ) • unitTangent (θ + 2 * π / γ)) θ := by
      change HasDerivAt (r ∘ fun t ↦ t + 2 * π / γ) _ θ
      convert (hr (θ + 2 * π / γ)).scomp θ harg using 1; rw [one_smul]
    have hrot : HasDerivAt (fun t ↦ k • planarRot (2 * π / γ) (r t))
        (k • planarRot (2 * π / γ) (puiseuxSpiralRadius c γ θ • unitTangent θ)) θ :=
      ((planarRot (2 * π / γ)).toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt
        θ (hr θ)).const_smul k
    convert hshift.sub hrot using 1
    rw [map_smul, planarRot_unitTangent, smul_smul, puiseuxSpiralRadius_add_period hγ θ, sub_self]
  refine ⟨g θ₀, fun θ ↦ ?_⟩
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hg t).differentiableAt)
    (fun t ↦ (hg t).deriv) θ θ₀
  exact eq_add_of_sub_eq hconst

/-- Caustic similarity bridge for Puiseux evolute spirals via `reconstructCurve`. -/
theorem isCausticSimilarOn_reconstructCurve_puiseuxSpiralRadius {a α c γ θ₀ : ℝ} (r₀ : ℝ²)
    (hchar : ((c : ℂ) + (γ : ℂ) * Complex.I) *
        Complex.exp ((α : ℂ) * ((c : ℂ) + (γ : ℂ) * Complex.I)) = (a : ℂ)) :
    IsCausticSimilarOn Set.univ (reconstructCurve (puiseuxSpiralRadius c γ) θ₀ r₀)
      (puiseuxSpiralRadius c γ) (fun _ ↦ 0) (fun _ ↦ 0) a (α + π / 2) 1 := by
  simpa using isCausticSimilarOn_reconstructCurve_of_isDelaySkewSol
    (θ₀ := θ₀) (r₀ := r₀) (puiseuxSpiralRadius_isDelaySkewSol_evolute hchar)

/-- Canonical plane curve `r : ℝ → ℝ²` of the **Puiseux cuspidal spiral** with radius of
curvature `R(θ) = exp (c * θ) * sin (γ * θ)`, valid when `(c^2 + γ^2 - 1)^2 + 4*c^2 ≠ 0`. -/
noncomputable def puiseuxSpiralCurve (c γ θ : ℝ) : ℝ² :=
  let D := (c ^ 2 + γ ^ 2 - 1) ^ 2 + 4 * c ^ 2
  let p := c ^ 2 + γ ^ 2 - 1
  let q := 2 * c
  (Real.exp (c * θ) / D) •
    ((p * (c * Real.sin (γ * θ) - γ * Real.cos (γ * θ)) + q * Real.sin (γ * θ)) • unitTangent θ +
     (p * Real.sin (γ * θ) - q * (c * Real.sin (γ * θ) - γ * Real.cos (γ * θ))) • unitNormal θ)

/-- Definitional unfolding of `puiseuxSpiralCurve`. -/
theorem puiseuxSpiralCurve_def (c γ : ℝ) :
    puiseuxSpiralCurve c γ = fun θ ↦
      let D := (c ^ 2 + γ ^ 2 - 1) ^ 2 + 4 * c ^ 2
      let p := c ^ 2 + γ ^ 2 - 1
      let q := 2 * c
      (Real.exp (c * θ) / D) •
        ((p * (c * Real.sin (γ * θ) - γ * Real.cos (γ * θ)) + q * Real.sin (γ * θ)) •
            unitTangent θ +
         (p * Real.sin (γ * θ) - q * (c * Real.sin (γ * θ) - γ * Real.cos (γ * θ))) •
            unitNormal θ) := by rfl

/-- Pointwise evaluation of `puiseuxSpiralCurve`. -/
theorem puiseuxSpiralCurve_apply (c γ θ : ℝ) :
    puiseuxSpiralCurve c γ θ =
      let D := (c ^ 2 + γ ^ 2 - 1) ^ 2 + 4 * c ^ 2
      let p := c ^ 2 + γ ^ 2 - 1
      let q := 2 * c
      (Real.exp (c * θ) / D) •
        ((p * (c * Real.sin (γ * θ) - γ * Real.cos (γ * θ)) + q * Real.sin (γ * θ)) •
            unitTangent θ +
         (p * Real.sin (γ * θ) - q * (c * Real.sin (γ * θ) - γ * Real.cos (γ * θ))) •
            unitNormal θ) := by rfl

/-- Whenever `(c ^ 2 + γ ^ 2 - 1) ^ 2 + 4 * c ^ 2 ≠ 0` (equivalently `c ≠ 0 ∨ γ ^ 2 ≠ 1`),
`puiseuxSpiralCurve c γ` is inclination-parametrized by `puiseuxSpiralRadius c γ`. -/
theorem isInclinationParam_puiseuxSpiralCurve {c γ : ℝ}
    (hD : (c ^ 2 + γ ^ 2 - 1) ^ 2 + 4 * c ^ 2 ≠ 0) :
    IsInclinationParam (puiseuxSpiralCurve c γ) (puiseuxSpiralRadius c γ) := by
  rw [isInclinationParam_iff]; intro θ
  let D := (c ^ 2 + γ ^ 2 - 1) ^ 2 + 4 * c ^ 2; let p := c ^ 2 + γ ^ 2 - 1; let q := 2 * c
  let S : ℝ → ℝ := fun t ↦ Real.sin (γ * t); let C : ℝ → ℝ := fun t ↦ Real.cos (γ * t)
  let A : ℝ → ℝ := fun t ↦ c * S t - γ * C t
  let u : ℝ → ℝ := fun t ↦ p * A t + q * S t; let v : ℝ → ℝ := fun t ↦ p * S t - q * A t
  have hS : HasDerivAt S (γ * C θ) θ := by
    convert (Real.hasDerivAt_sin (γ * θ)).comp θ ((hasDerivAt_id θ).const_mul γ) using 1
    · ext t; simp [S]
    · simp [C]; ring
  have hC : HasDerivAt C (-γ * S θ) θ := by
    convert (Real.hasDerivAt_cos (γ * θ)).comp θ ((hasDerivAt_id θ).const_mul γ) using 1
    · ext t; simp [C]
    · simp [S]; ring
  have hA : HasDerivAt A (c * γ * C θ + γ ^ 2 * S θ) θ := by
    convert (hS.const_mul c).sub (hC.const_mul γ) using 1; ring
  have hu : HasDerivAt u (p * (c * γ * C θ + γ ^ 2 * S θ) + q * (γ * C θ)) θ :=
    (hA.const_mul p).add (hS.const_mul q)
  have hv : HasDerivAt v (p * (γ * C θ) - q * (c * γ * C θ + γ ^ 2 * S θ)) θ :=
    (hS.const_mul p).sub (hA.const_mul q)
  have hW : HasDerivAt (fun t ↦ u t • unitTangent t + v t • unitNormal t)
      (((p * (c * γ * C θ + γ ^ 2 * S θ) + q * (γ * C θ) - v θ) • unitTangent θ) +
       ((p * (γ * C θ) - q * (c * γ * C θ + γ ^ 2 * S θ) + u θ) • unitNormal θ)) θ := by
    convert (hu.smul (hasDerivAt_unitTangent θ)).add (hv.smul (hasDerivAt_unitNormal θ)) using 1
    simp only [smul_neg]; module
  have hE : HasDerivAt (fun t ↦ Real.exp (c * t) / D) (c * Real.exp (c * θ) / D) θ :=
    (hasDerivAt_exp_const_mul c θ).div_const D
  have htot := hE.smul hW
  have hfun : ((fun t ↦ Real.exp (c * t) / D) • fun t ↦ u t • unitTangent t + v t • unitNormal t) =
      puiseuxSpiralCurve c γ := by
    ext t; simp [puiseuxSpiralCurve_apply, D, p, q, u, v, A, S, C]
  rw [hfun] at htot; convert htot using 1
  have hcoefT : (c * Real.exp (c * θ) / D) * u θ + (Real.exp (c * θ) / D) *
      (p * (c * γ * C θ + γ ^ 2 * S θ) + q * (γ * C θ) - v θ) = puiseuxSpiralRadius c γ θ := by
    rw [show (c * Real.exp (c * θ) / D) * u θ + (Real.exp (c * θ) / D) *
        (p * (c * γ * C θ + γ ^ 2 * S θ) + q * (γ * C θ) - v θ) =
        ((c * Real.exp (c * θ)) * u θ + Real.exp (c * θ) *
          (p * (c * γ * C θ + γ ^ 2 * S θ) + q * (γ * C θ) - v θ)) / D by ring,
      show (c * Real.exp (c * θ)) * u θ + Real.exp (c * θ) *
        (p * (c * γ * C θ + γ ^ 2 * S θ) + q * (γ * C θ) - v θ) = Real.exp (c * θ) * S θ * D by
        dsimp [u, v, A, D, p, q, S, C]; ring,
      mul_div_cancel_right₀ _ hD, puiseuxSpiralRadius_apply]
  have hcoefN : (c * Real.exp (c * θ) / D) * v θ + (Real.exp (c * θ) / D) *
      (p * (γ * C θ) - q * (c * γ * C θ + γ ^ 2 * S θ) + u θ) = 0 := by
    rw [show (c * Real.exp (c * θ) / D) * v θ + (Real.exp (c * θ) / D) *
        (p * (γ * C θ) - q * (c * γ * C θ + γ ^ 2 * S θ) + u θ) =
        ((c * Real.exp (c * θ)) * v θ + Real.exp (c * θ) *
          (p * (γ * C θ) - q * (c * γ * C θ + γ ^ 2 * S θ) + u θ)) / D by ring,
      show (c * Real.exp (c * θ)) * v θ + Real.exp (c * θ) *
        (p * (γ * C θ) - q * (c * γ * C θ + γ ^ 2 * S θ) + u θ) = 0 by
        dsimp [u, v, A, p, q, S, C]; ring, zero_div]
  calc puiseuxSpiralRadius c γ θ • unitTangent θ
      = ((c * Real.exp (c * θ) / D) * u θ + (Real.exp (c * θ) / D) *
            (p * (c * γ * C θ + γ ^ 2 * S θ) + q * (γ * C θ) - v θ)) • unitTangent θ +
          ((c * Real.exp (c * θ) / D) * v θ + (Real.exp (c * θ) / D) *
            (p * (γ * C θ) - q * (c * γ * C θ + γ ^ 2 * S θ) + u θ)) • unitNormal θ := by
          rw [hcoefT, hcoefN, zero_smul, add_zero]
    _ = (Real.exp (c * θ) / D) •
            ((p * (c * γ * C θ + γ ^ 2 * S θ) + q * (γ * C θ) - v θ) • unitTangent θ +
              (p * (γ * C θ) - q * (c * γ * C θ + γ ^ 2 * S θ) + u θ) • unitNormal θ) +
          (c * Real.exp (c * θ) / D) • (u θ • unitTangent θ + v θ • unitNormal θ) := by module

/-- `puiseuxSpiralCurve c γ` agrees with `reconstructCurve (puiseuxSpiralRadius c γ)` from any
base inclination `θ₀`. -/
theorem puiseuxSpiralCurve_eq_reconstructCurve {c γ : ℝ}
    (hD : (c ^ 2 + γ ^ 2 - 1) ^ 2 + 4 * c ^ 2 ≠ 0) (θ₀ θ : ℝ) :
    puiseuxSpiralCurve c γ θ =
      reconstructCurve (puiseuxSpiralRadius c γ) θ₀ (puiseuxSpiralCurve c γ θ₀) θ :=
  eq_reconstructCurve_of_isInclinationParam (isInclinationParam_puiseuxSpiralCurve hD)
    (continuous_puiseuxSpiralRadius c γ) θ₀ θ

/-- Geometric caustic similarity of `puiseuxSpiralCurve c γ` whenever `c + γ * I` solves the
delay characteristic equation. -/
theorem isCausticSimilarOn_puiseuxSpiralCurve {φ₀ a α c γ : ℝ}
    (hcos : Real.cos φ₀ ≠ 0) (hD : (c ^ 2 + γ ^ 2 - 1) ^ 2 + 4 * c ^ 2 ≠ 0)
    (hchar : (((c : ℂ) + (γ : ℂ) * Complex.I) + (Real.tan φ₀ : ℂ)) *
        Complex.exp ((α : ℂ) * ((c : ℂ) + (γ : ℂ) * Complex.I)) =
      ((a / Real.cos φ₀ : ℝ) : ℂ)) :
    IsCausticSimilarOn Set.univ (puiseuxSpiralCurve c γ) (puiseuxSpiralRadius c γ)
      (fun _ ↦ φ₀) (fun _ ↦ 0) a (α + π / 2 - φ₀) 1 :=
  isCausticSimilarOn_of_isDelaySkewSol (isInclinationParam_puiseuxSpiralCurve hD)
    (puiseuxSpiralRadius_isDelaySkewSol hcos hchar)

/-- Exact position of the `n`-th cusp `θ_n = n * π / γ` along `puiseuxSpiralCurve c γ`. -/
theorem puiseuxSpiralCurve_cusp {c γ : ℝ} (hγ : γ ≠ 0) (n : ℤ) :
    let D : ℝ := (c ^ 2 + γ ^ 2 - 1) ^ 2 + 4 * c ^ 2
    let p : ℝ := c ^ 2 + γ ^ 2 - 1
    let q : ℝ := 2 * c
    puiseuxSpiralCurve c γ ((n : ℝ) * π / γ) =
      ((-1 : ℝ) ^ n * (-γ) * Real.exp (c * ((n : ℝ) * π / γ)) / D) •
        (p • unitTangent ((n : ℝ) * π / γ) - q • unitNormal ((n : ℝ) * π / γ)) := by
  intro D p q
  rw [puiseuxSpiralCurve_apply, show γ * ((n : ℝ) * π / γ) = (n : ℝ) * π by field_simp [hγ],
    Real.sin_int_mul_pi, Real.cos_int_mul_pi]
  module

private lemma norm_smul_unitTangent_sub_unitNormal (p q θ : ℝ) :
    ‖p • unitTangent θ - q • unitNormal θ‖ = Real.sqrt (p ^ 2 + q ^ 2) := by
  have hsq : ‖p • unitTangent θ - q • unitNormal θ‖ ^ 2 = p ^ 2 + q ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [real_inner_smul_left, real_inner_smul_right, inner_unitTangent_self,
      inner_unitNormal_self, inner_unitTangent_unitNormal, inner_unitNormal_unitTangent]
    ring
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma denom_pos_of_ne_zero {c γ : ℝ}
    (hD : (c ^ 2 + γ ^ 2 - 1) ^ 2 + 4 * c ^ 2 ≠ 0) :
    0 < (c ^ 2 + γ ^ 2 - 1) ^ 2 + 4 * c ^ 2 := lt_of_le_of_ne (by positivity) hD.symm

/-- **Cusps lie on a logarithmic spiral (radius law)**: at `θ_n = n * π / γ`,
`‖puiseuxSpiralCurve c γ θ_n‖ = (|γ| / √D) * exp (c * θ_n)`. -/
theorem puiseuxSpiralCurve_cusp_norm {c γ : ℝ} (hγ : γ ≠ 0)
    (hD : (c ^ 2 + γ ^ 2 - 1) ^ 2 + 4 * c ^ 2 ≠ 0) (n : ℤ) :
    ‖puiseuxSpiralCurve c γ ((n : ℝ) * π / γ)‖ =
      (|γ| / Real.sqrt ((c ^ 2 + γ ^ 2 - 1) ^ 2 + 4 * c ^ 2)) *
        Real.exp (c * ((n : ℝ) * π / γ)) := by
  have hDpos := denom_pos_of_ne_zero hD
  rw [puiseuxSpiralCurve_cusp hγ n, norm_smul, norm_smul_unitTangent_sub_unitNormal,
    show (c ^ 2 + γ ^ 2 - 1) ^ 2 + (2 * c) ^ 2 = (c ^ 2 + γ ^ 2 - 1) ^ 2 + 4 * c ^ 2 by ring,
    Real.norm_eq_abs, abs_div, abs_of_pos hDpos, abs_mul, abs_mul, abs_zpow,
    abs_neg, abs_one, one_zpow, one_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
  have hsqrt : Real.sqrt ((c ^ 2 + γ ^ 2 - 1) ^ 2 + 4 * c ^ 2) ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hD hsqrt]
  linear_combination (|γ| * Real.exp (c * ((n : ℝ) * π / γ))) * Real.sq_sqrt hDpos.le

/-- **Consecutive cusps along a logarithmic spiral**: advancing `n ↦ n + 1` scales and rotates
the cusp position by `(-exp (c * π / γ)) • planarRot (π / γ)`. -/
theorem puiseuxSpiralCurve_cusp_step {c γ : ℝ} (hγ : γ ≠ 0) (n : ℤ) :
    puiseuxSpiralCurve c γ (((n + 1 : ℤ) : ℝ) * π / γ) =
      (-Real.exp (c * π / γ)) •
        planarRot (π / γ) (puiseuxSpiralCurve c γ ((n : ℝ) * π / γ)) := by
  rw [puiseuxSpiralCurve_cusp hγ (n + 1), puiseuxSpiralCurve_cusp hγ n, map_smul, map_sub,
    map_smul, map_smul, planarRot_unitTangent, planarRot_unitNormal, smul_smul,
    show (n : ℝ) * π / γ + π / γ = ((n + 1 : ℤ) : ℝ) * π / γ by push_cast; ring]
  congr 1
  have hpow : (-1 : ℝ) ^ (n + 1 : ℤ) = -((-1 : ℝ) ^ n) := by
    rw [zpow_add₀ (by norm_num), zpow_one]; ring
  have hexp : Real.exp (c * (((n + 1 : ℤ) : ℝ) * π / γ)) =
      Real.exp (c * π / γ) * Real.exp (c * ((n : ℝ) * π / γ)) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [hpow, hexp]; ring

private lemma planarRot_int_mul_pi (n : ℤ) (v : ℝ²) :
    planarRot ((n : ℝ) * π) v = (-1 : ℝ) ^ n • v := by
  ext i; fin_cases i <;> simp [planarRot_apply_zero, planarRot_apply_one,
    Real.cos_int_mul_pi, Real.sin_int_mul_pi]

/-- **Cusps lie on an explicit logarithmic spiral**: for every `n : ℤ`, the cusp
`puiseuxSpiralCurve c γ (n * π / γ)` equals `exp (c * θ_n) • planarRot ((1 + γ) * θ_n)`
applied to `puiseuxSpiralCurve c γ 0`. -/
theorem puiseuxSpiralCurve_cusp_logSpiral {c γ : ℝ} (hγ : γ ≠ 0) (n : ℤ) :
    let θ := (n : ℝ) * π / γ
    puiseuxSpiralCurve c γ θ =
      Real.exp (c * θ) • planarRot ((1 + γ) * θ) (puiseuxSpiralCurve c γ 0) := by
  intro θ
  have h0 := puiseuxSpiralCurve_cusp (c := c) hγ 0
  simp only [Int.cast_zero, zero_mul, zero_div, mul_zero, Real.exp_zero, zpow_zero,
    one_mul, mul_one] at h0
  rw [puiseuxSpiralCurve_cusp hγ n, h0, map_smul, map_sub, map_smul, map_smul, smul_smul,
    show (1 + γ) * θ = (n : ℝ) * π + θ by dsimp [θ]; field_simp [hγ]; ring,
    planarRot_add, planarRot_int_mul_pi, planarRot_add, planarRot_int_mul_pi,
    planarRot_unitTangent, planarRot_unitNormal, zero_add, smul_sub, smul_smul, smul_smul]
  dsimp [θ]; simp only [smul_sub, smul_smul]
  congr 1 <;> congr 1 <;> ring

private lemma puiseuxSpiralCurve_cusp_inner_raw {c γ : ℝ} (hγ : γ ≠ 0) (n : ℤ) :
    ⟪puiseuxSpiralCurve c γ ((n : ℝ) * π / γ), unitTangent ((n : ℝ) * π / γ)⟫_ℝ =
      (-1 : ℝ) ^ n * (-γ) * Real.exp (c * ((n : ℝ) * π / γ)) * (c ^ 2 + γ ^ 2 - 1) /
        ((c ^ 2 + γ ^ 2 - 1) ^ 2 + 4 * c ^ 2) := by
  rw [puiseuxSpiralCurve_cusp hγ n, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, inner_unitTangent_self, inner_unitNormal_unitTangent]
  ring

/-- **Constant angle between tangent and radius vector at cusps**: for `γ ≠ 0` and
`(c ^ 2 + γ ^ 2 - 1) ^ 2 + 4 * c ^ 2 ≠ 0`, the signed cosine of the angle between the cusp
position vector and `(-1 : ℝ) ^ n • unitTangent (n * π / γ)` is independent of `n`. -/
theorem puiseuxSpiralCurve_cusp_inner_unitTangent {c γ : ℝ} (hγ : γ ≠ 0)
    (hD : (c ^ 2 + γ ^ 2 - 1) ^ 2 + 4 * c ^ 2 ≠ 0) (n : ℤ) :
    ⟪puiseuxSpiralCurve c γ ((n : ℝ) * π / γ),
        (-1 : ℝ) ^ n • unitTangent ((n : ℝ) * π / γ)⟫_ℝ /
      ‖puiseuxSpiralCurve c γ ((n : ℝ) * π / γ)‖ =
      -(γ / |γ|) * ((c ^ 2 + γ ^ 2 - 1) / Real.sqrt ((c ^ 2 + γ ^ 2 - 1) ^ 2 + 4 * c ^ 2)) := by
  have hDpos := denom_pos_of_ne_zero hD
  have hpow : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num
  rw [real_inner_smul_right, puiseuxSpiralCurve_cusp_inner_raw hγ n,
    puiseuxSpiralCurve_cusp_norm hγ hD n]
  set D := (c ^ 2 + γ ^ 2 - 1) ^ 2 + 4 * c ^ 2; set E := Real.exp (c * ((n : ℝ) * π / γ))
  have hE : E ≠ 0 := Real.exp_ne_zero _; have hsqrt : Real.sqrt D ≠ 0 := by positivity
  have habs_γ : |γ| ≠ 0 := abs_ne_zero.mpr hγ
  have hnum : (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * (-γ) * E * (c ^ 2 + γ ^ 2 - 1) / D) =
      -(γ * E * (c ^ 2 + γ ^ 2 - 1) / D) := by
    calc _ = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (-γ) * E * (c ^ 2 + γ ^ 2 - 1) / D := by ring
      _ = -(γ * E * (c ^ 2 + γ ^ 2 - 1) / D) := by rw [hpow, one_mul]; ring
  have hsqrt_div : Real.sqrt D / D = 1 / Real.sqrt D := by
    rw [div_eq_div_iff hD hsqrt, one_mul, ← sq, Real.sq_sqrt hDpos.le]
  calc _ = -(γ * E * (c ^ 2 + γ ^ 2 - 1) / D) / (|γ| / Real.sqrt D * E) := by rw [hnum]
    _ = -(γ / |γ|) * ((c ^ 2 + γ ^ 2 - 1) * (Real.sqrt D / D)) := by
          field_simp [hD, hE, hsqrt, habs_γ]
    _ = -(γ / |γ|) * ((c ^ 2 + γ ^ 2 - 1) / Real.sqrt D) := by rw [hsqrt_div]; ring

private lemma hasDerivAt_normSq_puiseuxSpiralCurve {c γ : ℝ}
    (hD : (c ^ 2 + γ ^ 2 - 1) ^ 2 + 4 * c ^ 2 ≠ 0) (θ : ℝ) :
    HasDerivAt (fun t ↦ ‖puiseuxSpiralCurve c γ t‖ ^ 2)
      (Real.sin (γ * θ) * (2 * Real.exp (c * θ) *
        ⟪puiseuxSpiralCurve c γ θ, unitTangent θ⟫_ℝ)) θ := by
  have hr := isInclinationParam_iff.mp (isInclinationParam_puiseuxSpiralCurve hD) θ
  rw [show (fun t ↦ ‖puiseuxSpiralCurve c γ t‖ ^ 2) =
      fun t ↦ ⟪puiseuxSpiralCurve c γ t, puiseuxSpiralCurve c γ t⟫_ℝ by
    ext t; rw [real_inner_self_eq_norm_sq]]
  convert HasDerivAt.inner ℝ hr hr using 1
  rw [real_inner_comm (puiseuxSpiralCurve c γ θ), real_inner_smul_right, puiseuxSpiralRadius_apply]
  ring

private lemma deriv_deriv_normSq_puiseuxSpiralCurve_cusp {c γ : ℝ} (hγ : γ ≠ 0)
    (hD : (c ^ 2 + γ ^ 2 - 1) ^ 2 + 4 * c ^ 2 ≠ 0) (n : ℤ) :
    deriv (fun t ↦ ‖puiseuxSpiralCurve c γ t‖ ^ 2) ((n : ℝ) * π / γ) = 0 ∧
      deriv (deriv (fun t ↦ ‖puiseuxSpiralCurve c γ t‖ ^ 2)) ((n : ℝ) * π / γ) =
        -2 * γ ^ 2 * Real.exp (2 * c * ((n : ℝ) * π / γ)) * (c ^ 2 + γ ^ 2 - 1) /
          ((c ^ 2 + γ ^ 2 - 1) ^ 2 + 4 * c ^ 2) := by
  set θ₀ := (n : ℝ) * π / γ
  have harg : γ * θ₀ = (n : ℝ) * π := by dsimp [θ₀]; field_simp [hγ]
  have hsin0 : Real.sin (γ * θ₀) = 0 := by rw [harg, Real.sin_int_mul_pi]
  have hcos0 : Real.cos (γ * θ₀) = (-1 : ℝ) ^ n := by rw [harg, Real.cos_int_mul_pi]
  let g : ℝ → ℝ := fun t ↦ 2 * Real.exp (c * t) * ⟪puiseuxSpiralCurve c γ t, unitTangent t⟫_ℝ
  have hderiv_fun : deriv (fun t ↦ ‖puiseuxSpiralCurve c γ t‖ ^ 2) =
      fun t ↦ Real.sin (γ * t) * g t := funext fun t ↦
    (hasDerivAt_normSq_puiseuxSpiralCurve hD t).deriv
  have hg_diff : DifferentiableAt ℝ g θ₀ := by
    have hr_diff := (isInclinationParam_iff.mp
      (isInclinationParam_puiseuxSpiralCurve hD) θ₀).differentiableAt
    exact ((hasDerivAt_exp_const_mul c θ₀).differentiableAt.const_mul 2).mul
      (DifferentiableAt.inner ℝ hr_diff (hasDerivAt_unitTangent θ₀).differentiableAt)
  have hsin_deriv : HasDerivAt (fun t ↦ Real.sin (γ * t)) (γ * Real.cos (γ * θ₀)) θ₀ := by
    convert (Real.hasDerivAt_sin (γ * θ₀)).comp θ₀ ((hasDerivAt_id θ₀).const_mul γ) using 1
    · ext t; simp
    · ring
  have h2_deriv := hsin_deriv.fun_mul hg_diff.hasDerivAt
  have hpow : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num
  have hexp : Real.exp (c * θ₀) * Real.exp (c * θ₀) = Real.exp (2 * c * θ₀) := by
    rw [← Real.exp_add]; congr 1; ring
  refine ⟨by rw [hderiv_fun]; simp [hsin0], ?_⟩
  rw [hderiv_fun, h2_deriv.deriv, hsin0, hcos0, zero_mul, add_zero]
  dsimp [g, θ₀]; rw [puiseuxSpiralCurve_cusp_inner_raw hγ n]
  calc _ = -2 * γ ^ 2 * ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (Real.exp (c * θ₀) * Real.exp (c * θ₀)) *
          (c ^ 2 + γ ^ 2 - 1) / ((c ^ 2 + γ ^ 2 - 1) ^ 2 + 4 * c ^ 2) := by ring
    _ = -2 * γ ^ 2 * Real.exp (2 * c * θ₀) * (c ^ 2 + γ ^ 2 - 1) /
          ((c ^ 2 + γ ^ 2 - 1) ^ 2 + 4 * c ^ 2) := by rw [hpow, hexp, mul_one]

/-- **Radius extremality (`c^2 + γ^2 > 1`)**: when `1 < c ^ 2 + γ ^ 2` and `γ ≠ 0`,
`‖puiseuxSpiralCurve c γ θ‖` attains a local maximum at every cusp `θ = n * π / γ`. -/
theorem puiseuxSpiralCurve_cusp_isLocalMax {c γ : ℝ} (hγ : γ ≠ 0) (hp : 1 < c ^ 2 + γ ^ 2)
    (n : ℤ) :
    IsLocalMax (fun θ ↦ ‖puiseuxSpiralCurve c γ θ‖) ((n : ℝ) * π / γ) ∧
      deriv (deriv (fun θ ↦ ‖puiseuxSpiralCurve c γ θ‖ ^ 2)) ((n : ℝ) * π / γ) < 0 := by
  have hD : (c ^ 2 + γ ^ 2 - 1) ^ 2 + 4 * c ^ 2 ≠ 0 :=
    (show 0 < (c ^ 2 + γ ^ 2 - 1) ^ 2 + 4 * c ^ 2 by nlinarith [sq_nonneg c]).ne'
  obtain ⟨h1, h2⟩ := deriv_deriv_normSq_puiseuxSpiralCurve_cusp hγ hD n
  have hneg : deriv (deriv (fun θ ↦ ‖puiseuxSpiralCurve c γ θ‖ ^ 2)) ((n : ℝ) * π / γ) < 0 := by
    rw [h2, div_neg_iff]; refine Or.inr ⟨?_, denom_pos_of_ne_zero hD⟩
    linarith [mul_pos (mul_pos (mul_pos two_pos (sq_pos_of_ne_zero hγ))
      (Real.exp_pos (2 * c * ((n : ℝ) * π / γ)))) (show 0 < c ^ 2 + γ ^ 2 - 1 by linarith)]
  have hmaxSq := isLocalMax_of_deriv_deriv_neg hneg h1
    (hasDerivAt_normSq_puiseuxSpiralCurve hD ((n : ℝ) * π / γ)).continuousAt
  exact ⟨hmaxSq.mono fun θ hθ ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hθ, hneg⟩

/-- **Radius extremality (`c^2 + γ^2 < 1`)**: when `c ^ 2 + γ ^ 2 < 1` and `γ ≠ 0`,
`‖puiseuxSpiralCurve c γ θ‖` attains a local minimum at every cusp `θ = n * π / γ`. -/
theorem puiseuxSpiralCurve_cusp_isLocalMin {c γ : ℝ} (hγ : γ ≠ 0) (hp : c ^ 2 + γ ^ 2 < 1)
    (n : ℤ) :
    IsLocalMin (fun θ ↦ ‖puiseuxSpiralCurve c γ θ‖) ((n : ℝ) * π / γ) ∧
      0 < deriv (deriv (fun θ ↦ ‖puiseuxSpiralCurve c γ θ‖ ^ 2)) ((n : ℝ) * π / γ) := by
  have hD : (c ^ 2 + γ ^ 2 - 1) ^ 2 + 4 * c ^ 2 ≠ 0 :=
    (show 0 < (c ^ 2 + γ ^ 2 - 1) ^ 2 + 4 * c ^ 2 by nlinarith [sq_nonneg c]).ne'
  obtain ⟨h1, h2⟩ := deriv_deriv_normSq_puiseuxSpiralCurve_cusp hγ hD n
  have hpos : 0 < deriv (deriv (fun θ ↦ ‖puiseuxSpiralCurve c γ θ‖ ^ 2)) ((n : ℝ) * π / γ) := by
    rw [h2]; refine div_pos ?_ (denom_pos_of_ne_zero hD)
    linarith [mul_pos (mul_pos (mul_pos two_pos (sq_pos_of_ne_zero hγ))
      (Real.exp_pos (2 * c * ((n : ℝ) * π / γ)))) (show 0 < 1 - (c ^ 2 + γ ^ 2) by linarith)]
  have hminSq := isLocalMin_of_deriv_deriv_pos hpos h1
    (hasDerivAt_normSq_puiseuxSpiralCurve hD ((n : ℝ) * π / γ)).continuousAt
  exact ⟨hminSq.mono fun θ hθ ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hθ, hpos⟩

/-- **Boundary case `c ^ 2 + γ ^ 2 = 1` (tangent orthogonal to radius vector at cusps)**. -/
theorem puiseuxSpiralCurve_cusp_orthogonal_of_unitNorm {c γ : ℝ} (hγ : γ ≠ 0)
    (hp : c ^ 2 + γ ^ 2 = 1) (n : ℤ) :
    ⟪puiseuxSpiralCurve c γ ((n : ℝ) * π / γ), unitTangent ((n : ℝ) * π / γ)⟫_ℝ = 0 := by
  rw [puiseuxSpiralCurve_cusp_inner_raw hγ n, hp, sub_self, mul_zero, zero_div]

/-- **Boundary case `c ^ 2 + γ ^ 2 = 1` (collinear cusps)**: when `c ^ 2 + γ ^ 2 = 1`,
`c ≠ 0`, and `∃ k : ℤ, (k : ℝ) * γ = 1`, all cusps lie on a single line through the origin. -/
theorem puiseuxSpiralCurve_cusp_collinear_of_unitNorm {c γ : ℝ} (hc : c ≠ 0)
    (hp : c ^ 2 + γ ^ 2 = 1) (hk : ∃ k : ℤ, (k : ℝ) * γ = 1) :
    IsInclinationParam (puiseuxSpiralCurve c γ) (puiseuxSpiralRadius c γ) ∧
      Collinear ℝ (Set.range fun n : ℤ ↦ puiseuxSpiralCurve c γ ((n : ℝ) * π / γ)) := by
  have hD : (c ^ 2 + γ ^ 2 - 1) ^ 2 + 4 * c ^ 2 ≠ 0 := by rw [hp]; positivity
  refine ⟨isInclinationParam_puiseuxSpiralCurve hD, ?_⟩
  obtain ⟨k, hk⟩ := hk
  have hγ : γ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hk; exact zero_ne_one hk
  have hunitNormal_pi : ∀ m : ℤ, unitNormal ((m : ℝ) * π) = (-1 : ℝ) ^ m • unitNormal 0 := by
    intro m; ext i; fin_cases i <;> simp [Real.sin_int_mul_pi, Real.cos_int_mul_pi]
  rw [collinear_iff_exists_forall_eq_smul_vadd]; refine ⟨0, unitNormal 0, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hθ : (n : ℝ) * π / γ = ((n * k : ℤ) : ℝ) * π := by
    rw [div_eq_iff hγ]
    calc (n : ℝ) * π = (n : ℝ) * π * ((k : ℝ) * γ) := by rw [hk, mul_one]
      _ = ((n * k : ℤ) : ℝ) * π * γ := by push_cast; ring
  have hcusp := puiseuxSpiralCurve_cusp (c := c) hγ n; dsimp only at hcusp
  rw [hp, sub_self, zero_smul, zero_sub, zero_pow two_ne_zero, zero_add, hθ,
    hunitNormal_pi (n * k)] at hcusp
  refine ⟨((-1 : ℝ) ^ n * (-γ) * Real.exp (c * (((n * k : ℤ) : ℝ) * π)) / (4 * c ^ 2)) *
      (-(2 * c) * (-1 : ℝ) ^ (n * k)), ?_⟩
  dsimp only
  rw [hθ, hcusp, vadd_eq_add, add_zero, smul_neg, smul_smul, smul_smul, ← neg_smul]
  congr 1; ring

end PuiseuxSpirals

/-! ### Section 4: Concrete Delay and Puiseux Spiral Witnesses -/

section ConcreteWitnesses

/-- Explicit finite real-mode delay solution at `φ₀ = 0, a = 1, α = 1`: `exp (W₀(1) * θ)`. -/
theorem isDelaySkewSol_lambertW_one :
    IsDelaySkewSol (fun θ ↦ Real.exp (Real.lambertW 1 * θ)) 0 1 1 := by
  have hW := Real.lambertW_mul_exp (x := 1) (by linarith [Real.exp_pos (-1)])
  simpa using isDelaySkewSol_exp_of_charEq (φ₀ := 0) (a := 1) (α := 1) (A := 1)
    (by norm_num) (by simpa [Real.tan_zero, Real.cos_zero] using hW)

/-- Explicit convergent infinite-series delay solution (`φ₀ = 0, a = 1, α = 1`) with strictly
positive amplitudes `0 < A k` across an ascending sequence of oscillatory modes `0 < η k`. -/
theorem exists_infiniteSeries_isDelaySkewSol_one :
    ∃ ξ η A : ℕ → ℝ, (∀ k, 0 < η k) ∧ StrictMono η ∧ (∀ k, 0 < A k) ∧
      IsDelaySkewSol (fun θ ↦ Real.exp (Real.lambertW 1 * θ) +
        ∑' k : ℕ, Real.exp (ξ k * θ) * (A k * Real.cos (η k * θ))) 0 1 1 := by
  obtain ⟨ξ, η, hη_pos, hη_mono, hplus, _⟩ :=
    exists_strictMono_delayCharComplexRoots (φ₀ := 0) (a := 1) (α := 1)
      (by norm_num) one_ne_zero one_ne_zero
  let A : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k * Real.exp (-((k : ℝ) + 1) * |ξ k|)
  have hA_pos : ∀ k, 0 < A k := fun k ↦ by dsimp [A]; positivity
  have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hbound : ∀ M > 0, Summable fun k : ℕ ↦ Real.exp (|ξ k| * M) * (|A k| + |(0 : ℝ)|) :=
    fun M _ ↦ by
      obtain ⟨N, hN⟩ := exists_nat_ge M; rw [← summable_nat_add_iff N]
      refine .of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
        ((summable_nat_add_iff N).mpr hgeom)
      set m : ℕ := k + N
      have hm_ge : M ≤ (m : ℝ) + 1 := by
        have : (m : ℝ) = (k : ℝ) + (N : ℝ) := by simp [m]
        linarith [Nat.cast_nonneg (α := ℝ) k, hN]
      have hexp_prod : Real.exp (|ξ m| * M) * Real.exp (-((m : ℝ) + 1) * |ξ m|) ≤ 1 := by
        rw [← Real.exp_add, Real.exp_le_one_iff]
        linarith [mul_le_mul_of_nonneg_left hm_ge (abs_nonneg (ξ m))]
      simp only [abs_zero, add_zero, abs_of_pos (hA_pos m)]
      calc Real.exp (|ξ m| * M) * A m
          = (1 / 2 : ℝ) ^ m * (Real.exp (|ξ m| * M) * Real.exp (-((m : ℝ) + 1) * |ξ m|)) := by
              dsimp [A]; ring
        _ ≤ (1 / 2 : ℝ) ^ m * 1 := by gcongr
        _ = (1 / 2 : ℝ) ^ m := by ring
  have hW : ((Real.lambertW 1 : ℝ) + Real.tan 0) * Real.exp (1 * Real.lambertW 1) =
      1 / Real.cos 0 := by
    simpa [Real.tan_zero, Real.cos_zero] using
      Real.lambertW_mul_exp (x := 1) (by linarith [Real.exp_pos (-1)])
  have hsol := isDelaySkewSol_tsum_of_bound (φ₀ := 0) (a := 1) (α := 1) (lam₀ := Real.lambertW 1)
    (lam₁ := 0) (A₀ := 1) (A₁ := 0) (ξ := ξ) (η := η) (A := A) (B := 0)
    (by norm_num) (Or.inr hW) (Or.inl rfl) hplus hbound
  exact ⟨ξ, η, A, hη_pos, hη_mono, hA_pos, by simpa using hsol⟩

/-- Explicit **Puiseux cuspidal spiral** witness (`c = -1`, `γ = 1`, `α = 5 * π / 4`,
`a = sqrt 2 * exp (-5 * π / 4) > 0`). -/
theorem isDelaySkewSol_puiseuxSpiral_witness :
    IsDelaySkewSol (puiseuxSpiralRadius (-1) 1) 0
      (Real.sqrt 2 * Real.exp (-(5 * π / 4))) (5 * π / 4) ∧
    (∀ n : ℤ, puiseuxSpiralRadius (-1) 1 (n * π) = 0 ∧
      HasDerivAt (reconstructCurve (puiseuxSpiralRadius (-1) 1) 0 0) 0 (n * π)) ∧
    ∃ v₀ : ℝ², ∀ θ : ℝ,
      reconstructCurve (puiseuxSpiralRadius (-1) 1) 0 0 (θ + 2 * π) =
        v₀ + Real.exp (-2 * π) • reconstructCurve (puiseuxSpiralRadius (-1) 1) 0 0 θ := by
  have hchar : (((-1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((5 * π / 4 : ℝ) : ℂ) * (((-1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I)) =
      ((Real.sqrt 2 * Real.exp (-(5 * π / 4)) : ℝ) : ℂ) := by
    have hexp_split : Complex.exp (((5 * π / 4 : ℝ) : ℂ) * ((-1 : ℂ) + Complex.I)) =
        ((Real.exp (-(5 * π / 4)) : ℝ) : ℂ) * Complex.exp (((5 * π / 4 : ℝ) : ℂ) * Complex.I) := by
      rw [mul_add, mul_neg_one, Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    have htrig : Complex.exp (((5 * π / 4 : ℝ) : ℂ) * Complex.I) =
        ((-(Real.sqrt 2 / 2) : ℝ) : ℂ) + ((-(Real.sqrt 2 / 2) : ℝ) : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        show 5 * π / 4 = π / 4 + π by ring, Real.cos_add_pi, Real.sin_add_pi,
        Real.cos_pi_div_four, Real.sin_pi_div_four]
    rw [show ((-1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I = (-1 : ℂ) + Complex.I by norm_num,
      hexp_split, htrig]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat]
    linear_combination -((Real.exp (-(5 * π / 4)) : ℝ) : ℂ) * (Real.sqrt 2 : ℂ) / 2 * Complex.I_sq
  refine ⟨puiseuxSpiralRadius_isDelaySkewSol_evolute hchar, fun n ↦ by
    simpa using puiseuxSpiralRadius_cusp_vanish (c := -1) (γ := 1) (θ₀ := 0) (r₀ := 0)
      one_ne_zero n, ?_⟩
  obtain ⟨v₀, hv₀⟩ := reconstructCurve_puiseuxSpiralRadius_selfSimilar
    (c := -1) (γ := 1) (θ₀ := 0) (r₀ := 0) one_ne_zero
  refine ⟨v₀, fun θ ↦ ?_⟩
  have hrot : planarRot (2 * π / 1) = LinearIsometryEquiv.refl ℝ ℝ² := by
    rw [div_one, show (2 * π : ℝ) = π + π by ring]
    apply LinearIsometryEquiv.ext; intro v; rw [planarRot_add, planarRot_pi]; simp
  have hθ := hv₀ θ; rw [hrot] at hθ
  simpa [show 2 * π * (-1) / 1 = -2 * π by ring, div_one] using hθ

/-- Concrete boundary Puiseux spiral witness (`c = sqrt 3 / 2`, `γ = 1 / 2`, so `c^2 + γ^2 = 1`):
cusps occur at `θ_n = 2 * n * π`, the tangent is orthogonal to the radius vector at every cusp,
and all cusps are collinear. -/
theorem puiseuxSpiralCurve_boundary_collinear_witness :
    let c : ℝ := Real.sqrt 3 / 2
    let γ : ℝ := 1 / 2
    IsInclinationParam (puiseuxSpiralCurve c γ) (puiseuxSpiralRadius c γ) ∧
      (∀ n : ℤ, ⟪puiseuxSpiralCurve c γ ((n : ℝ) * π / γ),
          unitTangent ((n : ℝ) * π / γ)⟫_ℝ = 0) ∧
      Collinear ℝ (Set.range fun n : ℤ ↦ puiseuxSpiralCurve c γ ((n : ℝ) * π / γ)) := by
  intro c γ
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hγ : γ ≠ 0 := by dsimp [γ]; norm_num
  have hp : c ^ 2 + γ ^ 2 = 1 := by
    dsimp [c, γ]; linear_combination (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)) / 4
  exact ⟨(puiseuxSpiralCurve_cusp_collinear_of_unitNorm hc hp ⟨2, by dsimp [γ]; norm_num⟩).1,
    fun n ↦ puiseuxSpiralCurve_cusp_orthogonal_of_unitNorm hγ hp n,
    (puiseuxSpiralCurve_cusp_collinear_of_unitNorm hc hp ⟨2, by dsimp [γ]; norm_num⟩).2⟩

end ConcreteWitnesses

end Papers.arxiv_2206_09510

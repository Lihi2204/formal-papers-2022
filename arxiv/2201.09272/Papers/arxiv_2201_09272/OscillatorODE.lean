

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Albouy, Antonio J. Ureña, "An
   antimaximum principle for periodic solutions of a forced oscillator", arXiv:2201.09272,
   https://arxiv.org/abs/2201.09272, DOI: https://doi.org/10.1142/S0219199722500419. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Forced Linear Oscillator ODE and Fredholm Alternative

This module formalizes the basic linear ODE theory for the forced harmonic oscillator
`u'' + ω^2 u = h(θ)` with continuous `2π`-periodic forcing `h : ℝ → ℝ`:

1. **Equations and variation of constants**: `Oscillator.IsNonresonant`,
   `Oscillator.IsOscillatorSolution`, `Oscillator.variationOfConstantsSol`,
   `Oscillator.variationOfConstantsSol_one`, and
   `Oscillator.isOscillatorSolution_variationOfConstantsSol`.
2. **Solution structure**: uniqueness of homogeneous solutions up to `(cos(ωθ), sin(ωθ))`
   (`Oscillator.eq_cos_add_sin_of_isOscillatorSolution_zero`) and general affine solution structure
   (`Oscillator.exists_eq_add_cos_sin_of_isOscillatorSolution`).
3. **Fredholm alternative**: necessity and sufficiency of nonresonance at nonzero integer
   frequencies (`Oscillator.isNonresonant_of_isOscillatorSolution_of_periodic`,
   `Oscillator.periodic_of_isOscillatorSolution_of_isNonresonant`,
   `Oscillator.isNonresonant_iff_exists_periodic_oscillatorSolution`), and unique `2π`-periodic
   solvability at non-integer positive frequencies
   (`Oscillator.existsUnique_periodic_oscillatorSolution_of_not_int`).

## Main declarations

* `Oscillator.IsNonresonant`, `Oscillator.isNonresonant_iff`.
* `Oscillator.IsOscillatorSolution`, `Oscillator.isOscillatorSolution_iff`.
* `Oscillator.variationOfConstantsSol`, `Oscillator.variationOfConstantsSol_def`,
  `Oscillator.variationOfConstantsSol_apply`, `Oscillator.variationOfConstantsSol_one`.
* `Oscillator.periodic_deriv`.
* `Oscillator.isOscillatorSolution_variationOfConstantsSol`.
* `Oscillator.eq_cos_add_sin_of_isOscillatorSolution_zero`.
* `Oscillator.exists_eq_add_cos_sin_of_isOscillatorSolution`.
* `Oscillator.isNonresonant_of_isOscillatorSolution_of_periodic`.
* `Oscillator.periodic_of_isOscillatorSolution_of_isNonresonant`.
* `Oscillator.isNonresonant_iff_exists_periodic_oscillatorSolution`.
* `Oscillator.existsUnique_periodic_oscillatorSolution_of_not_int`.

## Source correspondence

Corresponds to Section 1 (`\label{sec:intro}`, `\label{eq1}`, `\label{eq2}`, Remark (iii)) of
`main.tex` (`arXiv:2201.09272`).
-/

@[expose] public section

namespace Papers.arxiv_2201_09272.Oscillator

open MeasureTheory intervalIntegral

/-- The nonresonance orthogonality condition at frequency `ω` for a forcing term `h : ℝ → ℝ`:
both `∫ θ in 0..2π, h θ * cos (ω * θ)` and `∫ θ in 0..2π, h θ * sin (ω * θ)` vanish. -/
def IsNonresonant (ω : ℝ) (h : ℝ → ℝ) : Prop :=
  (∫ θ in (0 : ℝ)..2 * Real.pi, h θ * Real.cos (ω * θ)) = 0 ∧
    (∫ θ in (0 : ℝ)..2 * Real.pi, h θ * Real.sin (ω * θ)) = 0

@[simp, grind =]
theorem isNonresonant_iff (ω : ℝ) (h : ℝ → ℝ) :
    IsNonresonant ω h ↔
      (∫ θ in (0 : ℝ)..2 * Real.pi, h θ * Real.cos (ω * θ)) = 0 ∧
        (∫ θ in (0 : ℝ)..2 * Real.pi, h θ * Real.sin (ω * θ)) = 0 :=
  Iff.rfl

/-- `u : ℝ → ℝ` is a classical `C^2` solution to the forced linear oscillator equation
`u''(θ) + ω^2 * u(θ) = h(θ)`. -/
def IsOscillatorSolution (ω : ℝ) (h u : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 u ∧ ∀ θ : ℝ, deriv (deriv u) θ + ω ^ 2 * u θ = h θ

@[simp, grind =]
theorem isOscillatorSolution_iff (ω : ℝ) (h u : ℝ → ℝ) :
    IsOscillatorSolution ω h u ↔
      ContDiff ℝ 2 u ∧ ∀ θ : ℝ, deriv (deriv u) θ + ω ^ 2 * u θ = h θ :=
  Iff.rfl

/-- The variation-of-constants solution formula for `u'' + ω^2 * u = h` with parameters `α, β`.
When `ω = 1`, this coincides with
`(α + ∫_0^θ h(τ) cos τ dτ) sin θ - (β + ∫_0^θ h(τ) sin τ dτ) cos θ`. -/
noncomputable def variationOfConstantsSol (ω : ℝ) (h : ℝ → ℝ) (α β θ : ℝ) : ℝ :=
  ((α + ∫ τ in (0 : ℝ)..θ, h τ * Real.cos (ω * τ)) * Real.sin (ω * θ) -
    (β + ∫ τ in (0 : ℝ)..θ, h τ * Real.sin (ω * τ)) * Real.cos (ω * θ)) / ω

/-- Definitional expansion of `variationOfConstantsSol`. -/
theorem variationOfConstantsSol_def (ω : ℝ) (h : ℝ → ℝ) (α β : ℝ) :
    variationOfConstantsSol ω h α β = fun θ ↦
      ((α + ∫ τ in (0 : ℝ)..θ, h τ * Real.cos (ω * τ)) * Real.sin (ω * θ) -
        (β + ∫ τ in (0 : ℝ)..θ, h τ * Real.sin (ω * τ)) * Real.cos (ω * θ)) / ω :=
  rfl

@[simp, grind =]
theorem variationOfConstantsSol_apply (ω : ℝ) (h : ℝ → ℝ) (α β θ : ℝ) :
    variationOfConstantsSol ω h α β θ =
      ((α + ∫ τ in (0 : ℝ)..θ, h τ * Real.cos (ω * τ)) * Real.sin (ω * θ) -
        (β + ∫ τ in (0 : ℝ)..θ, h τ * Real.sin (ω * τ)) * Real.cos (ω * θ)) / ω :=
  rfl

/-- Specialization of `variationOfConstantsSol` at `ω = 1`. -/
theorem variationOfConstantsSol_one (h : ℝ → ℝ) (α β θ : ℝ) :
    variationOfConstantsSol 1 h α β θ =
      (α + ∫ τ in (0 : ℝ)..θ, h τ * Real.cos τ) * Real.sin θ -
        (β + ∫ τ in (0 : ℝ)..θ, h τ * Real.sin τ) * Real.cos θ := by
  simp [variationOfConstantsSol_apply]

/-- The derivative of a `T`-periodic function `u : ℝ → ℝ` is `T`-periodic. -/
theorem periodic_deriv {u : ℝ → ℝ} {T : ℝ} (hper : Function.Periodic u T) :
    Function.Periodic (deriv u) T := by
  intro θ
  have heq : (fun t ↦ u (t + T)) = u := funext hper
  have hcomp := deriv_comp_add_const u T θ
  simpa [heq] using hcomp.symm

private lemma hasDerivAt_cos_mul (ω θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (ω * t)) (-(ω * Real.sin (ω * θ))) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ ω * t) ω θ := by
    simpa using (hasDerivAt_id θ).const_mul ω
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.cos (ω * t)) (-Real.sin (ω * θ) * ω) θ :=
    (Real.hasDerivAt_cos (ω * θ)).comp θ h1
  convert h2 using 1
  ring

private lemma hasDerivAt_sin_mul (ω θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (ω * t)) (ω * Real.cos (ω * θ)) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ ω * t) ω θ := by
    simpa using (hasDerivAt_id θ).const_mul ω
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (ω * t)) (Real.cos (ω * θ) * ω) θ :=
    (Real.hasDerivAt_sin (ω * θ)).comp θ h1
  convert h2 using 1
  ring

private lemma hasDerivAt_variationOfConstantsSol {ω : ℝ} (hω : ω ≠ 0) {h : ℝ → ℝ}
    (hh : Continuous h) (α β θ : ℝ) :
    HasDerivAt (variationOfConstantsSol ω h α β)
      ((α + ∫ τ in (0 : ℝ)..θ, h τ * Real.cos (ω * τ)) * Real.cos (ω * θ) +
        (β + ∫ τ in (0 : ℝ)..θ, h τ * Real.sin (ω * τ)) * Real.sin (ω * θ)) θ := by
  have hcont_c : Continuous (fun τ ↦ h τ * Real.cos (ω * τ)) :=
    hh.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hcont_s : Continuous (fun τ ↦ h τ * Real.sin (ω * τ)) :=
    hh.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hIc : HasDerivAt (fun t ↦ α + ∫ τ in (0 : ℝ)..t, h τ * Real.cos (ω * τ))
      (h θ * Real.cos (ω * θ)) θ := by
    simpa using (integral_hasDerivAt_right (hcont_c.intervalIntegrable 0 θ)
      (hcont_c.stronglyMeasurableAtFilter volume (nhds θ)) hcont_c.continuousAt).const_add α
  have hIs : HasDerivAt (fun t ↦ β + ∫ τ in (0 : ℝ)..t, h τ * Real.sin (ω * τ))
      (h θ * Real.sin (ω * θ)) θ := by
    simpa using (integral_hasDerivAt_right (hcont_s.intervalIntegrable 0 θ)
      (hcont_s.stronglyMeasurableAtFilter volume (nhds θ)) hcont_s.continuousAt).const_add β
  have hnum := (hIc.mul (hasDerivAt_sin_mul ω θ)).sub (hIs.mul (hasDerivAt_cos_mul ω θ))
  have hdiv := hnum.div_const ω
  have hdiv' : HasDerivAt (variationOfConstantsSol ω h α β)
      ((h θ * Real.cos (ω * θ) * Real.sin (ω * θ) +
          (α + ∫ τ in (0 : ℝ)..θ, h τ * Real.cos (ω * τ)) * (ω * Real.cos (ω * θ)) -
        (h θ * Real.sin (ω * θ) * Real.cos (ω * θ) +
          (β + ∫ τ in (0 : ℝ)..θ, h τ * Real.sin (ω * τ)) * -(ω * Real.sin (ω * θ)))) / ω) θ := by
    simpa [variationOfConstantsSol_def, Pi.mul_def, Pi.sub_def] using hdiv
  convert hdiv' using 1
  field_simp [hω]
  ring

private lemma hasDerivAt_deriv_variationOfConstantsSol {ω : ℝ} (hω : ω ≠ 0) {h : ℝ → ℝ}
    (hh : Continuous h) (α β θ : ℝ) :
    HasDerivAt (deriv (variationOfConstantsSol ω h α β))
      (h θ - ω ^ 2 * variationOfConstantsSol ω h α β θ) θ := by
  have hderiv_eq : deriv (variationOfConstantsSol ω h α β) = fun t ↦
      (α + ∫ τ in (0 : ℝ)..t, h τ * Real.cos (ω * τ)) * Real.cos (ω * t) +
        (β + ∫ τ in (0 : ℝ)..t, h τ * Real.sin (ω * τ)) * Real.sin (ω * t) := by
    ext t
    exact (hasDerivAt_variationOfConstantsSol hω hh α β t).deriv
  rw [hderiv_eq]
  have hcont_c : Continuous (fun τ ↦ h τ * Real.cos (ω * τ)) :=
    hh.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hcont_s : Continuous (fun τ ↦ h τ * Real.sin (ω * τ)) :=
    hh.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hIc : HasDerivAt (fun t ↦ α + ∫ τ in (0 : ℝ)..t, h τ * Real.cos (ω * τ))
      (h θ * Real.cos (ω * θ)) θ := by
    simpa using (integral_hasDerivAt_right (hcont_c.intervalIntegrable 0 θ)
      (hcont_c.stronglyMeasurableAtFilter volume (nhds θ)) hcont_c.continuousAt).const_add α
  have hIs : HasDerivAt (fun t ↦ β + ∫ τ in (0 : ℝ)..t, h τ * Real.sin (ω * τ))
      (h θ * Real.sin (ω * θ)) θ := by
    simpa using (integral_hasDerivAt_right (hcont_s.intervalIntegrable 0 θ)
      (hcont_s.stronglyMeasurableAtFilter volume (nhds θ)) hcont_s.continuousAt).const_add β
  have hsum := (hIc.mul (hasDerivAt_cos_mul ω θ)).add (hIs.mul (hasDerivAt_sin_mul ω θ))
  convert hsum using 1
  simp only [variationOfConstantsSol_apply]
  have hpyth : Real.cos (ω * θ) ^ 2 + Real.sin (ω * θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq (ω * θ)
  have hnum : h θ * (Real.cos (ω * θ) ^ 2 + Real.sin (ω * θ) ^ 2) = h θ := by rw [hpyth, mul_one]
  field_simp [hω]
  linarith [hnum]

/-- For any `ω ≠ 0` and continuous forcing `h`, the variation-of-constants function
`variationOfConstantsSol ω h α β` is a `C^2` solution of `u'' + ω^2 u = h`. -/
theorem isOscillatorSolution_variationOfConstantsSol {ω : ℝ} (hω : ω ≠ 0) {h : ℝ → ℝ}
    (hh : Continuous h) (α β : ℝ) :
    IsOscillatorSolution ω h (variationOfConstantsSol ω h α β) := by
  have hdiff1 : Differentiable ℝ (variationOfConstantsSol ω h α β) := fun θ ↦
    (hasDerivAt_variationOfConstantsSol hω hh α β θ).differentiableAt
  have hdiff2 : Differentiable ℝ (deriv (variationOfConstantsSol ω h α β)) := fun θ ↦
    (hasDerivAt_deriv_variationOfConstantsSol hω hh α β θ).differentiableAt
  have hode : ∀ θ, deriv (deriv (variationOfConstantsSol ω h α β)) θ +
      ω ^ 2 * variationOfConstantsSol ω h α β θ = h θ := fun θ ↦ by
    have h2 := (hasDerivAt_deriv_variationOfConstantsSol hω hh α β θ).deriv
    linarith
  have hcont2 : Continuous (deriv (deriv (variationOfConstantsSol ω h α β))) := by
    have heq : deriv (deriv (variationOfConstantsSol ω h α β)) =
        fun θ ↦ h θ - ω ^ 2 * variationOfConstantsSol ω h α β θ := by
      ext θ; linarith [hode θ]
    rw [heq]
    exact hh.sub (continuous_const.mul hdiff1.continuous)
  refine ⟨?_, hode⟩
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨hdiff1, by simp, ?_⟩
  rw [show ((1 : ℕ) : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv]
  exact ⟨hdiff2, by simp, contDiff_zero.mpr hcont2⟩

/-- Every `C^2` solution of the homogeneous oscillator equation `u'' + ω^2 u = 0` (`ω ≠ 0`) is
determined by its initial data `u 0` and `u' 0`. -/
theorem eq_cos_add_sin_of_isOscillatorSolution_zero {ω : ℝ} (hω : ω ≠ 0) {u : ℝ → ℝ}
    (hu : IsOscillatorSolution ω 0 u) (θ : ℝ) :
    u θ = u 0 * Real.cos (ω * θ) + (deriv u 0 / ω) * Real.sin (ω * θ) := by
  set a : ℝ := u 0
  set b : ℝ := deriv u 0 / ω
  set w : ℝ → ℝ := fun t ↦ u t - (a * Real.cos (ω * t) + b * Real.sin (ω * t))
  have hdiff1 : Differentiable ℝ u := hu.1.differentiable (by norm_num)
  have hdiff2 : Differentiable ℝ (deriv u) := by
    have h1 : ContDiff ℝ 1 (deriv u) := by
      have := hu.1
      rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv]
        at this
      exact this.2.2
    exact h1.differentiable (by norm_num)
  have hw_deriv : ∀ t, HasDerivAt w
      (deriv u t - (-a * ω * Real.sin (ω * t) + b * ω * Real.cos (ω * t))) t := fun t ↦ by
    have hcs : HasDerivAt (fun s ↦ a * Real.cos (ω * s) + b * Real.sin (ω * s))
        (a * (-(ω * Real.sin (ω * t))) + b * (ω * Real.cos (ω * t))) t :=
      ((hasDerivAt_cos_mul ω t).const_mul a).add ((hasDerivAt_sin_mul ω t).const_mul b)
    convert (hdiff1 t).hasDerivAt.sub hcs using 1
    ring
  have hw'_deriv : ∀ t, HasDerivAt (deriv w) (-(ω ^ 2 * w t)) t := fun t ↦ by
    have heq : deriv w = fun s ↦
        deriv u s - (-a * ω * Real.sin (ω * s) + b * ω * Real.cos (ω * s)) := by
      ext s; exact (hw_deriv s).deriv
    rw [heq]
    have h1 := (hdiff2 t).hasDerivAt
    have h2 : HasDerivAt (fun s ↦ -a * ω * Real.sin (ω * s) + b * ω * Real.cos (ω * s))
        (-a * ω * (ω * Real.cos (ω * t)) + b * ω * (-(ω * Real.sin (ω * t)))) t :=
      ((hasDerivAt_sin_mul ω t).const_mul (-a * ω)).add
        ((hasDerivAt_cos_mul ω t).const_mul (b * ω))
    have hode : deriv (deriv u) t = -(ω ^ 2 * u t) := by
      have := hu.2 t; simp only [Pi.zero_apply] at this; linarith
    convert h1.sub h2 using 1
    simp only [w, hode]
    ring
  set E : ℝ → ℝ := fun t ↦ ω ^ 2 * (w t) ^ 2 + (deriv w t) ^ 2
  have hE_deriv : ∀ t, HasDerivAt E 0 t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ ω ^ 2 * (w s) ^ 2)
        (ω ^ 2 * (2 * w t * deriv w t)) t := by
      have hsq := (hw_deriv t).pow 2
      convert hsq.const_mul (ω ^ 2) using 1
      rw [(hw_deriv t).deriv]
      ring
    have h2 : HasDerivAt (fun s ↦ (deriv w s) ^ 2) (2 * deriv w t * (-(ω ^ 2 * w t))) t := by
      convert (hw'_deriv t).pow 2 using 1
      ring
    convert h1.add h2 using 1
    ring
  have hE_const : E θ = E 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hE_deriv t).differentiableAt)
      (fun t ↦ (hE_deriv t).deriv) θ 0
  have hw0 : w 0 = 0 := by simp [w, a]
  have hw'0 : deriv w 0 = 0 := by
    rw [(hw_deriv 0).deriv]
    simp [b, div_mul_cancel₀ _ hω]
  have hE0 : E 0 = 0 := by simp [E, hw0, hw'0]
  have hEθ : ω ^ 2 * (w θ) ^ 2 + (deriv w θ) ^ 2 = 0 := by simpa [E, hE0] using hE_const
  have hwθ_sq : (w θ) ^ 2 = 0 := by
    have hpos : 0 < ω ^ 2 := sq_pos_of_ne_zero hω
    nlinarith [sq_nonneg (w θ), sq_nonneg (deriv w θ)]
  have hwθ : w θ = 0 := sq_eq_zero_iff.mp hwθ_sq
  simp only [w, sub_eq_zero] at hwθ
  exact hwθ

/-- Any two `C^2` solutions of `u'' + ω^2 u = h` (`ω ≠ 0`) differ by a linear combination of
`cos (ω * θ)` and `sin (ω * θ)`. -/
theorem exists_eq_add_cos_sin_of_isOscillatorSolution {ω : ℝ} (hω : ω ≠ 0) {h u₀ u : ℝ → ℝ}
    (hu₀ : IsOscillatorSolution ω h u₀) (hu : IsOscillatorSolution ω h u) :
    ∃ α β : ℝ, ∀ θ : ℝ, u θ = u₀ θ + α * Real.cos (ω * θ) + β * Real.sin (ω * θ) := by
  have hdiff_sol : IsOscillatorSolution ω 0 (fun θ ↦ u θ - u₀ θ) := by
    refine ⟨hu.1.sub hu₀.1, fun θ ↦ ?_⟩
    have hderiv_sub : deriv (fun t ↦ u t - u₀ t) = fun t ↦ deriv u t - deriv u₀ t := by
      ext t
      exact deriv_sub ((hu.1.differentiable (by norm_num)) t)
        ((hu₀.1.differentiable (by norm_num)) t)
    have hdiff2 : Differentiable ℝ (deriv u) := by
      have h1 := hu.1
      rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv]
        at h1
      exact h1.2.2.differentiable (by norm_num)
    have hdiff2₀ : Differentiable ℝ (deriv u₀) := by
      have h1 := hu₀.1
      rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv]
        at h1
      exact h1.2.2.differentiable (by norm_num)
    rw [hderiv_sub]
    have hsub : deriv (fun t ↦ deriv u t - deriv u₀ t) θ =
        deriv (deriv u) θ - deriv (deriv u₀) θ :=
      deriv_sub (hdiff2 θ) (hdiff2₀ θ)
    rw [hsub]
    have h1 := hu.2 θ
    have h2 := hu₀.2 θ
    simp only [Pi.zero_apply]
    linarith
  refine ⟨u 0 - u₀ 0, deriv (fun t ↦ u t - u₀ t) 0 / ω, fun θ ↦ ?_⟩
  have h := eq_cos_add_sin_of_isOscillatorSolution_zero hω hdiff_sol θ
  linarith

/-- Necessity of the nonresonance condition: for any `k : ℤ`, if `u'' + k^2 u = h` admits a
`2π`-periodic `C^2` solution `u`, then `h` satisfies `IsNonresonant k h`. -/
theorem isNonresonant_of_isOscillatorSolution_of_periodic {k : ℤ} {h u : ℝ → ℝ}
    (hu : IsOscillatorSolution (k : ℝ) h u) (hper : Function.Periodic u (2 * Real.pi)) :
    IsNonresonant (k : ℝ) h := by
  have hdiff1 : Differentiable ℝ u := hu.1.differentiable (by norm_num)
  have hcont_u' : ContDiff ℝ 1 (deriv u) := by
    have h1 := hu.1
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv] at h1
    exact h1.2.2
  have hdiff2 : Differentiable ℝ (deriv u) := hcont_u'.differentiable (by norm_num)
  have hcont_u'' : Continuous (deriv (deriv u)) := by
    have h1 := hcont_u'
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv] at h1
    exact contDiff_zero.mp h1.2.2
  have hper' : Function.Periodic (deriv u) (2 * Real.pi) := periodic_deriv hper
  have hcos_2pi : Real.cos ((k : ℝ) * (2 * Real.pi)) = 1 := by
    rw [show (k : ℝ) * (2 * Real.pi) = 0 + k * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.cos_zero]
  have hsin_2pi : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
    rw [show (k : ℝ) * (2 * Real.pi) = 0 + k * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi, Real.sin_zero]
  have hcos_ibp : (∫ θ in (0 : ℝ)..2 * Real.pi, h θ * Real.cos ((k : ℝ) * θ)) = 0 := by
    have hF : ∀ θ, HasDerivAt (fun t ↦ deriv u t * Real.cos ((k : ℝ) * t) +
        (k : ℝ) * u t * Real.sin ((k : ℝ) * t)) (h θ * Real.cos ((k : ℝ) * θ)) θ := fun θ ↦ by
      have h1 := (hdiff2 θ).hasDerivAt.mul (hasDerivAt_cos_mul (k : ℝ) θ)
      have h2 := ((hdiff1 θ).hasDerivAt.const_mul (k : ℝ)).mul (hasDerivAt_sin_mul (k : ℝ) θ)
      have hsum := h1.add h2
      convert hsum using 1
      have hode := hu.2 θ
      rw [← hode]
      ring
    have hcont_int : Continuous (fun θ ↦ h θ * Real.cos ((k : ℝ) * θ)) := by
      have hh : Continuous h := by
        have heq : h = fun θ ↦ deriv (deriv u) θ + (k : ℝ) ^ 2 * u θ :=
          funext fun θ ↦ (hu.2 θ).symm
        rw [heq]
        exact hcont_u''.add (continuous_const.mul hdiff1.continuous)
      exact hh.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    rw [integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hF θ)
      (hcont_int.intervalIntegrable 0 (2 * Real.pi))]
    have hu2pi : u (2 * Real.pi) = u 0 := by simpa using hper 0
    have hu'2pi : deriv u (2 * Real.pi) = deriv u 0 := by simpa using hper' 0
    simp [hu2pi, hu'2pi, hcos_2pi, hsin_2pi]
  have hsin_ibp : (∫ θ in (0 : ℝ)..2 * Real.pi, h θ * Real.sin ((k : ℝ) * θ)) = 0 := by
    have hF : ∀ θ, HasDerivAt (fun t ↦ deriv u t * Real.sin ((k : ℝ) * t) -
        (k : ℝ) * u t * Real.cos ((k : ℝ) * t)) (h θ * Real.sin ((k : ℝ) * θ)) θ := fun θ ↦ by
      have h1 := (hdiff2 θ).hasDerivAt.mul (hasDerivAt_sin_mul (k : ℝ) θ)
      have h2 := ((hdiff1 θ).hasDerivAt.const_mul (k : ℝ)).mul (hasDerivAt_cos_mul (k : ℝ) θ)
      have hsub := h1.sub h2
      convert hsub using 1
      have hode := hu.2 θ
      rw [← hode]
      ring
    have hcont_int : Continuous (fun θ ↦ h θ * Real.sin ((k : ℝ) * θ)) := by
      have hh : Continuous h := by
        have heq : h = fun θ ↦ deriv (deriv u) θ + (k : ℝ) ^ 2 * u θ :=
          funext fun θ ↦ (hu.2 θ).symm
        rw [heq]
        exact hcont_u''.add (continuous_const.mul hdiff1.continuous)
      exact hh.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    rw [integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hF θ)
      (hcont_int.intervalIntegrable 0 (2 * Real.pi))]
    have hu2pi : u (2 * Real.pi) = u 0 := by simpa using hper 0
    have hu'2pi : deriv u (2 * Real.pi) = deriv u 0 := by simpa using hper' 0
    simp [hu2pi, hu'2pi, hcos_2pi, hsin_2pi]
  exact ⟨hcos_ibp, hsin_ibp⟩

/-- Sufficiency of the nonresonance condition: for a nonzero integer frequency `k` and continuous
`2π`-periodic nonresonant forcing `h`, every `C^2` solution of `u'' + k^2 u = h` is
`2π`-periodic. -/
theorem periodic_of_isOscillatorSolution_of_isNonresonant {k : ℤ} (hk : k ≠ 0) {h u : ℝ → ℝ}
    (hh : Continuous h) (hper : Function.Periodic h (2 * Real.pi))
    (hnonres : IsNonresonant (k : ℝ) h) (hu : IsOscillatorSolution (k : ℝ) h u) :
    Function.Periodic u (2 * Real.pi) := by
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hcos_per : ∀ τ : ℝ, Real.cos ((k : ℝ) * (τ + 2 * Real.pi)) = Real.cos ((k : ℝ) * τ) :=
    fun τ ↦ by
      rw [show (k : ℝ) * (τ + 2 * Real.pi) = (k : ℝ) * τ + k * (2 * Real.pi) by ring,
        Real.cos_add_int_mul_two_pi]
  have hsin_per : ∀ τ : ℝ, Real.sin ((k : ℝ) * (τ + 2 * Real.pi)) = Real.sin ((k : ℝ) * τ) :=
    fun τ ↦ by
      rw [show (k : ℝ) * (τ + 2 * Real.pi) = (k : ℝ) * τ + k * (2 * Real.pi) by ring,
        Real.sin_add_int_mul_two_pi]
  have hper_voc : Function.Periodic (variationOfConstantsSol (k : ℝ) h 0 0) (2 * Real.pi) := by
    intro θ
    have hc_per : Function.Periodic (fun τ ↦ h τ * Real.cos ((k : ℝ) * τ)) (2 * Real.pi) :=
      hper.mul hcos_per
    have hs_per : Function.Periodic (fun τ ↦ h τ * Real.sin ((k : ℝ) * τ)) (2 * Real.pi) :=
      hper.mul hsin_per
    have hc_cont : Continuous (fun τ ↦ h τ * Real.cos ((k : ℝ) * τ)) :=
      hh.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    have hs_cont : Continuous (fun τ ↦ h τ * Real.sin ((k : ℝ) * τ)) :=
      hh.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    have hIc : (∫ τ in (0 : ℝ)..θ + 2 * Real.pi, h τ * Real.cos ((k : ℝ) * τ)) =
        ∫ τ in (0 : ℝ)..θ, h τ * Real.cos ((k : ℝ) * τ) := by
      have hsplit := integral_add_adjacent_intervals
        (hc_cont.intervalIntegrable 0 θ (μ := volume))
        (hc_cont.intervalIntegrable θ (θ + 2 * Real.pi) (μ := volume))
      have hper_int : (∫ τ in θ..θ + 2 * Real.pi, h τ * Real.cos ((k : ℝ) * τ)) =
          ∫ τ in (0 : ℝ)..2 * Real.pi, h τ * Real.cos ((k : ℝ) * τ) := by
        simpa [zero_add] using (hc_per.intervalIntegral_add_eq (0 : ℝ) θ).symm
      rw [← hsplit, hper_int, hnonres.1, add_zero]
    have hIs : (∫ τ in (0 : ℝ)..θ + 2 * Real.pi, h τ * Real.sin ((k : ℝ) * τ)) =
        ∫ τ in (0 : ℝ)..θ, h τ * Real.sin ((k : ℝ) * τ) := by
      have hsplit := integral_add_adjacent_intervals
        (hs_cont.intervalIntegrable 0 θ (μ := volume))
        (hs_cont.intervalIntegrable θ (θ + 2 * Real.pi) (μ := volume))
      have hper_int : (∫ τ in θ..θ + 2 * Real.pi, h τ * Real.sin ((k : ℝ) * τ)) =
          ∫ τ in (0 : ℝ)..2 * Real.pi, h τ * Real.sin ((k : ℝ) * τ) := by
        simpa [zero_add] using (hs_per.intervalIntegral_add_eq (0 : ℝ) θ).symm
      rw [← hsplit, hper_int, hnonres.2, add_zero]
    simp only [variationOfConstantsSol_apply, hIc, hIs]
    rw [hsin_per θ, hcos_per θ]
  obtain ⟨α, β, heq⟩ := exists_eq_add_cos_sin_of_isOscillatorSolution hk'
    (isOscillatorSolution_variationOfConstantsSol hk' hh 0 0) hu
  intro θ
  rw [heq (θ + 2 * Real.pi), heq θ, hper_voc θ, hcos_per θ, hsin_per θ]

/-- Fredholm alternative at nonzero integer frequencies: `u'' + k^2 u = h` has a `2π`-periodic
`C^2` solution if and only if `h` satisfies `IsNonresonant k h`. -/
theorem isNonresonant_iff_exists_periodic_oscillatorSolution {k : ℤ} (hk : k ≠ 0) {h : ℝ → ℝ}
    (hh : Continuous h) (hper : Function.Periodic h (2 * Real.pi)) :
    IsNonresonant (k : ℝ) h ↔
      ∃ u : ℝ → ℝ, IsOscillatorSolution (k : ℝ) h u ∧ Function.Periodic u (2 * Real.pi) := by
  refine ⟨fun hnonres ↦ ?_, fun ⟨u, hu, huper⟩ ↦
    isNonresonant_of_isOscillatorSolution_of_periodic hu huper⟩
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hsol := isOscillatorSolution_variationOfConstantsSol hk' hh 0 0
  exact ⟨variationOfConstantsSol (k : ℝ) h 0 0, hsol,
    periodic_of_isOscillatorSolution_of_isNonresonant hk hh hper hnonres hsol⟩

private lemma periodic_of_boundary_eq_of_isOscillatorSolution {ω T : ℝ} (hω : ω ≠ 0)
    {h u : ℝ → ℝ} (hper : Function.Periodic h T) (hu : IsOscillatorSolution ω h u)
    (huT : u T = u 0) (hu'T : deriv u T = deriv u 0) : Function.Periodic u T := by
  set v : ℝ → ℝ := fun θ ↦ u (θ + T)
  have hv : IsOscillatorSolution ω h v := by
    refine ⟨hu.1.comp (contDiff_id.add contDiff_const), fun θ ↦ ?_⟩
    have hderiv1 : deriv v = fun t ↦ deriv u (t + T) := by
      ext t; exact deriv_comp_add_const u T t
    have hderiv2 : deriv (deriv v) θ = deriv (deriv u) (θ + T) := by
      rw [hderiv1]; exact deriv_comp_add_const (deriv u) T θ
    rw [hderiv2]
    simpa [v, hper θ] using hu.2 (θ + T)
  have hdiff : IsOscillatorSolution ω 0 (fun θ ↦ v θ - u θ) := by
    refine ⟨hv.1.sub hu.1, fun θ ↦ ?_⟩
    have h1 : deriv (fun t ↦ v t - u t) = fun t ↦ deriv v t - deriv u t := by
      ext t
      exact deriv_sub ((hv.1.differentiable (by norm_num)) t)
        ((hu.1.differentiable (by norm_num)) t)
    have hv2 : Differentiable ℝ (deriv v) := by
      have h := hv.1
      rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv] at h
      exact h.2.2.differentiable (by norm_num)
    have hu2 : Differentiable ℝ (deriv u) := by
      have h := hu.1
      rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv] at h
      exact h.2.2.differentiable (by norm_num)
    rw [h1]
    have hsub : deriv (fun t ↦ deriv v t - deriv u t) θ = deriv (deriv v) θ - deriv (deriv u) θ :=
      deriv_sub (hv2 θ) (hu2 θ)
    rw [hsub]
    simp only [Pi.zero_apply]
    linarith [hv.2 θ, hu.2 θ]
  have h0 : v 0 - u 0 = 0 := by simp [v, huT]
  have h0' : deriv (fun t ↦ v t - u t) 0 = 0 := by
    have hsub : deriv (fun t ↦ v t - u t) 0 = deriv v 0 - deriv u 0 :=
      deriv_sub ((hv.1.differentiable (by norm_num)) 0) ((hu.1.differentiable (by norm_num)) 0)
    have hv'0 : deriv v 0 = deriv u T := by
      simpa [v] using deriv_comp_add_const u T 0
    linarith [hsub, hv'0, hu'T]
  intro θ
  have h := eq_cos_add_sin_of_isOscillatorSolution_zero hω hdiff θ
  simp only [h0, h0', zero_div, zero_mul, add_zero] at h
  linarith

/-- Fredholm alternative at non-integer positive frequencies: if `ω > 0` is not an integer and
`h` is continuous and `2π`-periodic, then `u'' + ω^2 u = h` has a unique `2π`-periodic `C^2`
solution. -/
theorem existsUnique_periodic_oscillatorSolution_of_not_int {ω : ℝ} (hω : 0 < ω)
    (hnotint : ∀ k : ℤ, ω ≠ (k : ℝ)) {h : ℝ → ℝ} (hh : Continuous h)
    (hper : Function.Periodic h (2 * Real.pi)) :
    ∃! u : ℝ → ℝ, IsOscillatorSolution ω h u ∧ Function.Periodic u (2 * Real.pi) := by
  have hω0 : ω ≠ 0 := hω.ne'
  set T : ℝ := 2 * Real.pi
  have hcos_ne_one : Real.cos (ω * T) ≠ 1 := by
    intro hcos
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (ω * T)).mp hcos
    have hT0 : T ≠ 0 := by positivity
    have hEq : ω = (k : ℝ) := mul_right_cancel₀ hT0 (by simpa [T] using hk.symm)
    exact hnotint k hEq
  set D : ℝ := 2 * (1 - Real.cos (ω * T))
  have hD : D ≠ 0 := by
    intro hD0
    apply hcos_ne_one
    linarith [hD0]
  set A : ℝ := ∫ τ in (0 : ℝ)..T, h τ * Real.cos (ω * τ)
  set B : ℝ := ∫ τ in (0 : ℝ)..T, h τ * Real.sin (ω * τ)
  set c : ℝ := Real.cos (ω * T)
  set s : ℝ := Real.sin (ω * T)
  have hpyth : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (ω * T)
  set α : ℝ := ((1 - c) * (A * c + B * s) + s * (B * c - A * s)) / D
  set β : ℝ := (-s * (A * c + B * s) + (1 - c) * (B * c - A * s)) / D
  set u₀ : ℝ → ℝ := variationOfConstantsSol ω h α β
  have hu₀_sol : IsOscillatorSolution ω h u₀ :=
    isOscillatorSolution_variationOfConstantsSol hω0 hh α β
  have hD_eq : D = 2 * (1 - c) := rfl
  have hid : (1 - c) ^ 2 + s ^ 2 = D := by nlinarith [hpyth, hD_eq]
  have h_sys1 : (1 - c) * α - s * β = A * c + B * s := by
    have hα : D * α = (1 - c) * (A * c + B * s) + s * (B * c - A * s) := mul_div_cancel₀ _ hD
    have hβ : D * β = -s * (A * c + B * s) + (1 - c) * (B * c - A * s) := mul_div_cancel₀ _ hD
    apply mul_left_cancel₀ hD
    have h2 : D * ((1 - c) * α - s * β) = (1 - c) * (D * α) - s * (D * β) := by ring
    rw [h2, hα, hβ]
    calc
      (1 - c) * ((1 - c) * (A * c + B * s) + s * (B * c - A * s)) -
          s * (-s * (A * c + B * s) + (1 - c) * (B * c - A * s))
          = ((1 - c) ^ 2 + s ^ 2) * (A * c + B * s) := by ring
      _ = D * (A * c + B * s) := by rw [hid]
  have h_sys2 : s * α + (1 - c) * β = B * c - A * s := by
    have hα : D * α = (1 - c) * (A * c + B * s) + s * (B * c - A * s) := mul_div_cancel₀ _ hD
    have hβ : D * β = -s * (A * c + B * s) + (1 - c) * (B * c - A * s) := mul_div_cancel₀ _ hD
    apply mul_left_cancel₀ hD
    have h2 : D * (s * α + (1 - c) * β) = s * (D * α) + (1 - c) * (D * β) := by ring
    rw [h2, hα, hβ]
    calc
      s * ((1 - c) * (A * c + B * s) + s * (B * c - A * s)) +
          (1 - c) * (-s * (A * c + B * s) + (1 - c) * (B * c - A * s))
          = ((1 - c) ^ 2 + s ^ 2) * (B * c - A * s) := by ring
      _ = D * (B * c - A * s) := by rw [hid]
  have hu₀_T : u₀ T = u₀ 0 := by
    simp only [u₀, variationOfConstantsSol_apply, integral_same, add_zero, mul_zero,
      Real.sin_zero, Real.cos_zero, mul_one, zero_sub]
    change ((α + A) * s - (β + B) * c) / ω = -β / ω
    congr 1
    linarith [h_sys2]
  have hu₀'_T : deriv u₀ T = deriv u₀ 0 := by
    rw [(hasDerivAt_variationOfConstantsSol hω0 hh α β T).deriv,
      (hasDerivAt_variationOfConstantsSol hω0 hh α β 0).deriv]
    simp only [integral_same, add_zero, mul_zero, Real.cos_zero, Real.sin_zero, mul_one]
    change (α + A) * c + (β + B) * s = α
    linarith [h_sys1]
  have hu₀_per : Function.Periodic u₀ T :=
    periodic_of_boundary_eq_of_isOscillatorSolution hω0 hper hu₀_sol hu₀_T hu₀'_T
  refine ⟨u₀, ⟨hu₀_sol, hu₀_per⟩, ?_⟩
  rintro u ⟨hu_sol, hu_per⟩
  obtain ⟨p, q, hpq⟩ := exists_eq_add_cos_sin_of_isOscillatorSolution hω0 hu₀_sol hu_sol
  have h1 : p * c + q * s = p := by
    have hT := hpq T
    have h0 := hpq 0
    have hper_u : u T = u 0 := by simpa using hu_per 0
    have hper_u0 : u₀ T = u₀ 0 := by simpa using hu₀_per 0
    simp only [mul_zero, Real.cos_zero, Real.sin_zero, mul_one, add_zero] at h0
    change u T = u₀ T + p * c + q * s at hT
    linarith
  have h2 : -p * s + q * c = q := by
    have hderiv_eq : ∀ θ, deriv u θ = deriv u₀ θ - p * ω * Real.sin (ω * θ) +
        q * ω * Real.cos (ω * θ) := fun θ ↦ by
      have hu_eq : u = fun t ↦ u₀ t + p * Real.cos (ω * t) + q * Real.sin (ω * t) := funext hpq
      rw [hu_eq]
      have h1' := ((hu₀_sol.1.differentiable (by norm_num)) θ).hasDerivAt
      have h2' := (hasDerivAt_cos_mul ω θ).const_mul p
      have h3' := (hasDerivAt_sin_mul ω θ).const_mul q
      have hsum := (h1'.add h2').add h3'
      have hsum' : HasDerivAt (fun t ↦ u₀ t + p * Real.cos (ω * t) + q * Real.sin (ω * t))
          (deriv u₀ θ + p * -(ω * Real.sin (ω * θ)) + q * (ω * Real.cos (ω * θ))) θ := by
        simpa [Pi.add_def] using hsum
      rw [hsum'.deriv]
      ring
    have hper_u' : deriv u T = deriv u 0 := by simpa using periodic_deriv hu_per 0
    have hper_u0' : deriv u₀ T = deriv u₀ 0 := by simpa using periodic_deriv hu₀_per 0
    have hT' := hderiv_eq T
    have h0' := hderiv_eq 0
    simp only [mul_zero, Real.sin_zero, Real.cos_zero, mul_one, sub_zero] at h0'
    change deriv u T = deriv u₀ T - p * ω * s + q * ω * c at hT'
    have hmul : ω * (-p * s + q * c) = ω * q := by linarith
    exact mul_left_cancel₀ hω0 hmul
  have hp0 : p = 0 := by
    have h1' : (1 - c) * p = q * s := by linarith
    have h2' : (1 - c) * q = -p * s := by linarith
    have hsq : (1 - c) ^ 2 * p = -s ^ 2 * p := by
      calc
        (1 - c) ^ 2 * p = (1 - c) * ((1 - c) * p) := by ring
        _ = (1 - c) * (q * s) := by rw [h1']
        _ = ((1 - c) * q) * s := by ring
        _ = (-p * s) * s := by rw [h2']
        _ = -s ^ 2 * p := by ring
    have hDp : D * p = 0 := by rw [← hid]; linarith [hsq]
    exact (mul_eq_zero.mp hDp).resolve_left hD
  have hq0 : q = 0 := by
    have h1' : (1 - c) * p = q * s := by linarith
    have h2' : (1 - c) * q = -p * s := by linarith
    have hsq : (1 - c) ^ 2 * q = -s ^ 2 * q := by
      calc
        (1 - c) ^ 2 * q = (1 - c) * ((1 - c) * q) := by ring
        _ = (1 - c) * (-p * s) := by rw [h2']
        _ = -(((1 - c) * p) * s) := by ring
        _ = -(q * s * s) := by rw [h1']
        _ = -s ^ 2 * q := by ring
    have hDq : D * q = 0 := by rw [← hid]; linarith [hsq]
    exact (mul_eq_zero.mp hDq).resolve_left hD
  ext θ
  simp [hpq θ, hp0, hq0]

end Papers.arxiv_2201_09272.Oscillator

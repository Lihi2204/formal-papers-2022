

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

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.Floor

/-!
# Piecewise-$C^2$ Profile for Higher Eigenvalues

This module constructs and establishes the regularity, pointwise bounds, and symmetry
properties of the $2\pi$-periodic $C^1$ and piecewise-$C^2$ function $u_*$ used in Section 4
(`\label{sec4}`) of Alain Albouy and Antonio J. Ureña, *An antimaximum principle for periodic
solutions of a forced oscillator* (`arXiv:2201.09272`).

## Main declarations

* `Oscillator.piecewiseCounterexample`, `Oscillator.piecewiseCounterexampleDeriv`,
  `Oscillator.piecewiseCounterexampleSecondDeriv`,
  `Oscillator.piecewiseCounterexampleKnots`: the $2\pi$-periodic $C^1$ and piecewise-$C^2$
  profile $u_*$ on $[-\pi, \pi)$ and its first and second derivatives off the discrete knot set.
* `Oscillator.periodic_piecewiseCounterexample`, `Oscillator.periodic_piecewiseCounterexampleDeriv`,
  `Oscillator.piecewiseCounterexample_neg`, `Oscillator.piecewiseCounterexample_zero`,
  `Oscillator.piecewiseCounterexample_three_pi_div`.
* `Oscillator.hasDerivAt_piecewiseCounterexample`, `Oscillator.deriv_piecewiseCounterexample`,
  `Oscillator.contDiff_one_piecewiseCounterexample`,
  `Oscillator.lipschitzWith_deriv_piecewiseCounterexample`,
  `Oscillator.absolutelyContinuousOnInterval_deriv_piecewiseCounterexample`.
* `Oscillator.countable_piecewiseCounterexampleKnots`,
  `Oscillator.ae_notMem_piecewiseCounterexampleKnots`,
  `Oscillator.hasDerivAt_deriv_piecewiseCounterexample_of_notMem`,
  `Oscillator.ae_deriv_deriv_piecewiseCounterexample`.
* `Oscillator.half_sq_le_piecewiseCounterexampleSecondDeriv_add_sq_mul`,
  `Oscillator.half_sq_le_deriv_deriv_piecewiseCounterexample_add_sq_mul`.
* `Oscillator.piecewiseCounterexample_three_pi_div_two_symm`: extra reflection symmetry about
  $\pi/2$ when $\omega = 3$.

## Source correspondence

Corresponds to the piecewise-$C^2$ construction $u_*$ in Section 4 (`\label{prop2}` and
Final Remark 1) of `main.tex` (`arXiv:2201.09272`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2201_09272.Oscillator

open MeasureTheory Set Filter Function

private def wrapPi (θ : ℝ) : ℝ :=
  θ - 2 * Real.pi * ⌊(θ + Real.pi) / (2 * Real.pi)⌋

private lemma wrapPi_mem_Ico (θ : ℝ) : wrapPi θ ∈ Ico (-Real.pi) Real.pi := by
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  have h1 : (⌊(θ + Real.pi) / (2 * Real.pi)⌋ : ℝ) ≤ (θ + Real.pi) / (2 * Real.pi) :=
    Int.floor_le _
  have h2 : (θ + Real.pi) / (2 * Real.pi) < ⌊(θ + Real.pi) / (2 * Real.pi)⌋ + 1 :=
    Int.lt_floor_add_one _
  have h1' : 2 * Real.pi * ⌊(θ + Real.pi) / (2 * Real.pi)⌋ ≤ θ + Real.pi := by
    have := mul_le_mul_of_nonneg_left h1 hpi.le
    rwa [mul_div_cancel₀ _ hpi.ne'] at this
  have h2' : θ + Real.pi < 2 * Real.pi * (⌊(θ + Real.pi) / (2 * Real.pi)⌋ + 1) := by
    have := mul_lt_mul_of_pos_left h2 hpi
    rwa [mul_div_cancel₀ _ hpi.ne'] at this
  exact ⟨by dsimp [wrapPi]; linarith, by dsimp [wrapPi]; linarith⟩

private lemma floor_eq_of_sub_mem_Ico {θ : ℝ} {k : ℤ}
    (h1 : -Real.pi ≤ θ - 2 * Real.pi * k) (h2 : θ - 2 * Real.pi * k < Real.pi) :
    ⌊(θ + Real.pi) / (2 * Real.pi)⌋ = k := by
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  rw [Int.floor_eq_iff]
  exact ⟨(le_div_iff₀ hpi).mpr (by linarith), (div_lt_iff₀ hpi).mpr (by linarith)⟩

private lemma wrapPi_eq_of_sub_mem_Ico {θ : ℝ} {k : ℤ}
    (h1 : -Real.pi ≤ θ - 2 * Real.pi * k) (h2 : θ - 2 * Real.pi * k < Real.pi) :
    wrapPi θ = θ - 2 * Real.pi * k := by
  simp only [wrapPi, floor_eq_of_sub_mem_Ico h1 h2]

private lemma wrapPi_eq_self {θ : ℝ} (h1 : -Real.pi ≤ θ) (h2 : θ < Real.pi) :
    wrapPi θ = θ := by
  simpa using wrapPi_eq_of_sub_mem_Ico (k := 0) (by simpa using h1) (by simpa using h2)

private lemma wrapPi_add_int_mul_two_pi (θ : ℝ) (k : ℤ) :
    wrapPi (θ + k * (2 * Real.pi)) = wrapPi θ := by
  have hm := wrapPi_mem_Ico θ
  have hsub : θ + k * (2 * Real.pi) - 2 * Real.pi *
      ((⌊(θ + Real.pi) / (2 * Real.pi)⌋ + k : ℤ) : ℝ) = wrapPi θ := by
    dsimp [wrapPi]; push_cast; ring
  have hk : ⌊(θ + k * (2 * Real.pi) + Real.pi) / (2 * Real.pi)⌋ =
      ⌊(θ + Real.pi) / (2 * Real.pi)⌋ + k :=
    floor_eq_of_sub_mem_Ico (hsub.symm ▸ hm.1) (hsub.symm ▸ hm.2)
  dsimp [wrapPi] at hsub ⊢
  rw [hk]
  push_cast
  ring

private lemma wrapPi_add_two_pi (θ : ℝ) : wrapPi (θ + 2 * Real.pi) = wrapPi θ := by
  simpa using wrapPi_add_int_mul_two_pi θ 1

private lemma wrapPi_neg (θ : ℝ) :
    wrapPi (-θ) = if wrapPi θ = -Real.pi then -Real.pi else -wrapPi θ := by
  set k : ℤ := ⌊(θ + Real.pi) / (2 * Real.pi)⌋
  have hm := wrapPi_mem_Ico θ
  have hwt : wrapPi θ = θ - 2 * Real.pi * k := rfl
  by_cases hneg : wrapPi θ = -Real.pi
  · rw [ite_eq_left hneg]
    have hθ : θ = 2 * Real.pi * k - Real.pi := by linarith
    have hsub : -θ - 2 * Real.pi * ((1 - k : ℤ) : ℝ) = -Real.pi := by
      rw [hθ]; push_cast; ring
    exact (wrapPi_eq_of_sub_mem_Ico (θ := -θ) (k := 1 - k)
      (by rw [hsub]) (by rw [hsub]; linarith [Real.pi_pos])).trans hsub
  · rw [ite_eq_right hneg]
    have hgt : -Real.pi < wrapPi θ := lt_of_le_of_ne hm.1 (Ne.symm hneg)
    have hsub : -θ - 2 * Real.pi * ((-k : ℤ) : ℝ) = -wrapPi θ := by
      rw [hwt]; push_cast; ring
    exact (wrapPi_eq_of_sub_mem_Ico (θ := -θ) (k := -k)
      (by rw [hsub]; linarith [hm.2]) (by rw [hsub]; linarith [hgt])).trans hsub

private lemma cos_int_mul_wrapPi {ω : ℤ} (θ : ℝ) :
    Real.cos ((ω : ℝ) * wrapPi θ) = Real.cos ((ω : ℝ) * θ) := by
  set k : ℤ := ⌊(θ + Real.pi) / (2 * Real.pi)⌋
  have harg : (ω : ℝ) * θ = (ω : ℝ) * wrapPi θ + ((ω * k : ℤ) : ℝ) * (2 * Real.pi) := by
    dsimp [wrapPi]; push_cast; ring
  rw [harg, Real.cos_add_int_mul_two_pi]

private lemma sin_int_mul_wrapPi {ω : ℤ} (θ : ℝ) :
    Real.sin ((ω : ℝ) * wrapPi θ) = Real.sin ((ω : ℝ) * θ) := by
  set k : ℤ := ⌊(θ + Real.pi) / (2 * Real.pi)⌋
  have harg : (ω : ℝ) * θ = (ω : ℝ) * wrapPi θ + ((ω * k : ℤ) : ℝ) * (2 * Real.pi) := by
    dsimp [wrapPi]; push_cast; ring
  rw [harg, Real.sin_add_int_mul_two_pi]

private lemma measurable_wrapPi : Measurable wrapPi := by
  change Measurable fun θ : ℝ ↦ θ - 2 * Real.pi * ⌊(θ + Real.pi) / (2 * Real.pi)⌋
  refine measurable_id.sub (measurable_const.mul ?_)
  exact (measurable_of_countable (Int.cast : ℤ → ℝ)).comp
    (((measurable_id.add_const _).div_const _).floor)

/-- Piecewise-$C^2$, globally-$C^1$, $2\pi$-periodic profile $u_*$: reduced to $[-\pi, \pi)$, it
equals $1/2 - \cos(\omega t)$ on $|t| \le \pi/\omega$, $3/2$ on
$\pi/\omega < |t| \le 2\pi/\omega$, and $1/2 + \cos(\omega t)$ for $2\pi/\omega < |t|$. -/
def piecewiseCounterexample (ω θ : ℝ) : ℝ :=
  let t := θ - 2 * Real.pi * ⌊(θ + Real.pi) / (2 * Real.pi)⌋
  if |t| ≤ Real.pi / ω then 1 / 2 - Real.cos (ω * t)
  else if |t| ≤ 2 * Real.pi / ω then 3 / 2
  else 1 / 2 + Real.cos (ω * t)

/-- Definitional formula for `Oscillator.piecewiseCounterexample`. -/
theorem piecewiseCounterexample_def (ω : ℝ) :
    piecewiseCounterexample ω = fun θ ↦
      let t := θ - 2 * Real.pi * ⌊(θ + Real.pi) / (2 * Real.pi)⌋
      if |t| ≤ Real.pi / ω then 1 / 2 - Real.cos (ω * t)
      else if |t| ≤ 2 * Real.pi / ω then 3 / 2
      else 1 / 2 + Real.cos (ω * t) := rfl

private lemma piecewiseCounterexample_eq_wrapPi (ω θ : ℝ) :
    piecewiseCounterexample ω θ =
      if |wrapPi θ| ≤ Real.pi / ω then 1 / 2 - Real.cos (ω * wrapPi θ)
      else if |wrapPi θ| ≤ 2 * Real.pi / ω then 3 / 2
      else 1 / 2 + Real.cos (ω * wrapPi θ) := rfl

/-- Explicit first derivative of `Oscillator.piecewiseCounterexample`. -/
def piecewiseCounterexampleDeriv (ω θ : ℝ) : ℝ :=
  let t := θ - 2 * Real.pi * ⌊(θ + Real.pi) / (2 * Real.pi)⌋
  if |t| ≤ Real.pi / ω then ω * Real.sin (ω * t)
  else if |t| ≤ 2 * Real.pi / ω then 0
  else -ω * Real.sin (ω * t)

/-- Definitional formula for `Oscillator.piecewiseCounterexampleDeriv`. -/
theorem piecewiseCounterexampleDeriv_def (ω : ℝ) :
    piecewiseCounterexampleDeriv ω = fun θ ↦
      let t := θ - 2 * Real.pi * ⌊(θ + Real.pi) / (2 * Real.pi)⌋
      if |t| ≤ Real.pi / ω then ω * Real.sin (ω * t)
      else if |t| ≤ 2 * Real.pi / ω then 0
      else -ω * Real.sin (ω * t) := rfl

private lemma piecewiseCounterexampleDeriv_eq_wrapPi (ω θ : ℝ) :
    piecewiseCounterexampleDeriv ω θ =
      if |wrapPi θ| ≤ Real.pi / ω then ω * Real.sin (ω * wrapPi θ)
      else if |wrapPi θ| ≤ 2 * Real.pi / ω then 0
      else -ω * Real.sin (ω * wrapPi θ) := rfl

/-- Explicit piecewise second derivative of `Oscillator.piecewiseCounterexample`, defined
everywhere and equal to `deriv (deriv (piecewiseCounterexample ω))` off the discrete knot set. -/
def piecewiseCounterexampleSecondDeriv (ω θ : ℝ) : ℝ :=
  let t := θ - 2 * Real.pi * ⌊(θ + Real.pi) / (2 * Real.pi)⌋
  if |t| < Real.pi / ω then ω ^ 2 * Real.cos (ω * t)
  else if |t| ≤ 2 * Real.pi / ω then 0
  else -ω ^ 2 * Real.cos (ω * t)

/-- Definitional formula for `Oscillator.piecewiseCounterexampleSecondDeriv`. -/
theorem piecewiseCounterexampleSecondDeriv_def (ω : ℝ) :
    piecewiseCounterexampleSecondDeriv ω = fun θ ↦
      let t := θ - 2 * Real.pi * ⌊(θ + Real.pi) / (2 * Real.pi)⌋
      if |t| < Real.pi / ω then ω ^ 2 * Real.cos (ω * t)
      else if |t| ≤ 2 * Real.pi / ω then 0
      else -ω ^ 2 * Real.cos (ω * t) := rfl

private lemma piecewiseCounterexampleSecondDeriv_eq_wrapPi (ω θ : ℝ) :
    piecewiseCounterexampleSecondDeriv ω θ =
      if |wrapPi θ| < Real.pi / ω then ω ^ 2 * Real.cos (ω * wrapPi θ)
      else if |wrapPi θ| ≤ 2 * Real.pi / ω then 0
      else -ω ^ 2 * Real.cos (ω * wrapPi θ) := rfl

/-- Measurability of `Oscillator.piecewiseCounterexampleSecondDeriv`. -/
theorem measurable_piecewiseCounterexampleSecondDeriv (ω : ℝ) :
    Measurable (piecewiseCounterexampleSecondDeriv ω) := by
  have heq : piecewiseCounterexampleSecondDeriv ω = fun θ ↦
      if |wrapPi θ| < Real.pi / ω then ω ^ 2 * Real.cos (ω * wrapPi θ)
      else if |wrapPi θ| ≤ 2 * Real.pi / ω then 0
      else -ω ^ 2 * Real.cos (ω * wrapPi θ) :=
    funext (piecewiseCounterexampleSecondDeriv_eq_wrapPi ω)
  rw [heq]
  have hw := measurable_wrapPi
  have hcos : Measurable fun θ ↦ ω ^ 2 * Real.cos (ω * wrapPi θ) :=
    measurable_const.mul (Real.measurable_cos.comp (measurable_const.mul hw))
  have hncos : Measurable fun θ ↦ -ω ^ 2 * Real.cos (ω * wrapPi θ) :=
    measurable_const.mul (Real.measurable_cos.comp (measurable_const.mul hw))
  have hlt_abs : MeasurableSet {θ : ℝ | |wrapPi θ| < Real.pi / ω} :=
    measurableSet_lt (continuous_abs.measurable.comp hw) measurable_const
  have hle_abs : MeasurableSet {θ : ℝ | |wrapPi θ| ≤ 2 * Real.pi / ω} :=
    measurableSet_le (continuous_abs.measurable.comp hw) measurable_const
  exact Measurable.ite hlt_abs hcos (Measurable.ite hle_abs measurable_const hncos)

/-- Uniform bound $|g(\theta)| \le \omega^2$ for `piecewiseCounterexampleSecondDeriv`. -/
theorem abs_piecewiseCounterexampleSecondDeriv_le (ω θ : ℝ) :
    |piecewiseCounterexampleSecondDeriv ω θ| ≤ ω ^ 2 := by
  rw [piecewiseCounterexampleSecondDeriv_eq_wrapPi]
  split_ifs
  · rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)
  · simp [sq_nonneg]
  · rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)

/-- Discrete knot set where `piecewiseCounterexampleDeriv` changes analytic branch, namely
points whose $[-\pi, \pi)$-representative has absolute value $\pi/\omega$ or $2\pi/\omega$. -/
def piecewiseCounterexampleKnots (ω : ℝ) : Set ℝ :=
  {θ : ℝ | |θ - 2 * Real.pi * ⌊(θ + Real.pi) / (2 * Real.pi)⌋| = Real.pi / ω ∨
    |θ - 2 * Real.pi * ⌊(θ + Real.pi) / (2 * Real.pi)⌋| = 2 * Real.pi / ω}

/-- Definitional characterization of `Oscillator.piecewiseCounterexampleKnots`. -/
theorem piecewiseCounterexampleKnots_def (ω : ℝ) :
    piecewiseCounterexampleKnots ω =
      {θ : ℝ | |θ - 2 * Real.pi * ⌊(θ + Real.pi) / (2 * Real.pi)⌋| = Real.pi / ω ∨
        |θ - 2 * Real.pi * ⌊(θ + Real.pi) / (2 * Real.pi)⌋| = 2 * Real.pi / ω} := rfl

/-- The piecewise profile `piecewiseCounterexample ω` is $2\pi$-periodic. -/
theorem periodic_piecewiseCounterexample (ω : ℝ) :
    Function.Periodic (piecewiseCounterexample ω) (2 * Real.pi) := fun θ ↦ by
  simp only [piecewiseCounterexample_eq_wrapPi, wrapPi_add_two_pi]

/-- The piecewise derivative `piecewiseCounterexampleDeriv ω` is $2\pi$-periodic. -/
theorem periodic_piecewiseCounterexampleDeriv (ω : ℝ) :
    Function.Periodic (piecewiseCounterexampleDeriv ω) (2 * Real.pi) := fun θ ↦ by
  simp only [piecewiseCounterexampleDeriv_eq_wrapPi, wrapPi_add_two_pi]

/-- The piecewise profile `piecewiseCounterexample ω` is even: $u_*(-\theta) = u_*(\theta)$. -/
theorem piecewiseCounterexample_neg (ω θ : ℝ) :
    piecewiseCounterexample ω (-θ) = piecewiseCounterexample ω θ := by
  by_cases h : wrapPi θ = -Real.pi
  · have hneg : wrapPi (-θ) = -Real.pi := by rw [wrapPi_neg, ite_eq_left h]
    simp only [piecewiseCounterexample_eq_wrapPi, h, hneg]
  · have hneg : wrapPi (-θ) = -wrapPi θ := by rw [wrapPi_neg, ite_eq_right h]
    simp only [piecewiseCounterexample_eq_wrapPi, hneg, abs_neg, mul_neg, Real.cos_neg]

private lemma two_pi_div_lt_pi {ω : ℤ} (hω : 3 ≤ ω) : 2 * Real.pi / (ω : ℝ) < Real.pi := by
  have hωpos : (0 : ℝ) < ω := by positivity
  rw [div_lt_iff₀ hωpos]
  have hω3 : (3 : ℝ) ≤ ω := by exact_mod_cast hω
  nlinarith [Real.pi_pos]

private lemma pi_div_lt_two_pi_div {ω : ℤ} (hω : 3 ≤ ω) :
    Real.pi / (ω : ℝ) < 2 * Real.pi / (ω : ℝ) := by
  have hωpos : (0 : ℝ) < ω := by positivity
  exact div_lt_div_of_pos_right (by linarith [Real.pi_pos]) hωpos

private lemma mul_pi_div_eq {ω : ℤ} (hω : 3 ≤ ω) :
    (ω : ℝ) * (Real.pi / (ω : ℝ)) = Real.pi := by
  have hωpos : (0 : ℝ) < ω := by positivity
  field_simp [hωpos.ne']

private lemma mul_two_pi_div_eq {ω : ℤ} (hω : 3 ≤ ω) :
    (ω : ℝ) * (2 * Real.pi / (ω : ℝ)) = 2 * Real.pi := by
  have hωpos : (0 : ℝ) < ω := by positivity
  field_simp [hωpos.ne']

private lemma piece_bounds {ω : ℤ} (hω : 3 ≤ ω) :
    (0 : ℝ) < ω ∧ 0 < Real.pi / (ω : ℝ) ∧
      Real.pi / (ω : ℝ) < 2 * Real.pi / (ω : ℝ) ∧ 2 * Real.pi / (ω : ℝ) < Real.pi := by
  have hωpos : (0 : ℝ) < ω := by positivity
  exact ⟨hωpos, div_pos Real.pi_pos hωpos, pi_div_lt_two_pi_div hω, two_pi_div_lt_pi hω⟩

/-- Evaluation of `piecewiseCounterexample ω` on the fundamental domain $[-\pi, \pi)$. -/
theorem piecewiseCounterexample_eq_of_mem_Ico (ω : ℝ) {θ : ℝ}
    (hθ : θ ∈ Ico (-Real.pi) Real.pi) :
    piecewiseCounterexample ω θ =
      if |θ| ≤ Real.pi / ω then 1 / 2 - Real.cos (ω * θ)
      else if |θ| ≤ 2 * Real.pi / ω then 3 / 2
      else 1 / 2 + Real.cos (ω * θ) := by
  rw [piecewiseCounterexample_eq_wrapPi, wrapPi_eq_self hθ.1 hθ.2]

/-- Evaluation of `piecewiseCounterexample ω` on the outer interval $(2\pi/\omega, 2\pi -
2\pi/\omega)$. -/
theorem piecewiseCounterexample_eq_outer_near_pi {ω : ℤ} (hω : 3 ≤ ω) {θ : ℝ}
    (h1 : 2 * Real.pi / (ω : ℝ) < θ) (h2 : θ < 2 * Real.pi - 2 * Real.pi / (ω : ℝ)) :
    piecewiseCounterexample ω θ = 1 / 2 + Real.cos ((ω : ℝ) * θ) := by
  have hωpos : (0 : ℝ) < ω := by positivity
  have hb0 : 0 < 2 * Real.pi / (ω : ℝ) := by positivity
  have ha := pi_div_lt_two_pi_div hω
  have hb := two_pi_div_lt_pi hω
  rw [piecewiseCounterexample_eq_wrapPi]
  rcases lt_or_ge θ Real.pi with hlt | hge
  · have hwrap : wrapPi θ = θ := wrapPi_eq_self (by linarith) hlt
    have habs : 2 * Real.pi / (ω : ℝ) < |wrapPi θ| := by
      rw [hwrap, abs_of_pos (by linarith)]; exact h1
    rw [ite_eq_right (not_le.mpr (ha.trans habs)), ite_eq_right (not_le.mpr habs), hwrap]
  · have hwrap : wrapPi θ = θ - 2 * Real.pi := by
      simpa using wrapPi_eq_of_sub_mem_Ico (θ := θ) (k := 1)
        (by push_cast; linarith) (by push_cast; linarith)
    have habs : 2 * Real.pi / (ω : ℝ) < |wrapPi θ| := by
      rw [hwrap, abs_of_neg (by linarith)]; linarith
    rw [ite_eq_right (not_le.mpr (ha.trans habs)), ite_eq_right (not_le.mpr habs),
      cos_int_mul_wrapPi]

private lemma piecewiseCounterexample_eq_outer_near_neg_pi {ω : ℤ} (hω : 3 ≤ ω) {θ : ℝ}
    (h1 : -2 * Real.pi + 2 * Real.pi / (ω : ℝ) < θ) (h2 : θ < -(2 * Real.pi / (ω : ℝ))) :
    piecewiseCounterexample ω θ = 1 / 2 + Real.cos ((ω : ℝ) * θ) := by
  rw [← piecewiseCounterexample_neg,
    piecewiseCounterexample_eq_outer_near_pi hω (by linarith) (by linarith)]
  simp [mul_neg, Real.cos_neg]

private lemma piecewiseCounterexampleDeriv_eq_outer_near_pi {ω : ℤ} (hω : 3 ≤ ω) {θ : ℝ}
    (h1 : 2 * Real.pi / (ω : ℝ) < θ) (h2 : θ < 2 * Real.pi - 2 * Real.pi / (ω : ℝ)) :
    piecewiseCounterexampleDeriv ω θ = -(ω : ℝ) * Real.sin ((ω : ℝ) * θ) := by
  have hωpos : (0 : ℝ) < ω := by positivity
  have hb0 : 0 < 2 * Real.pi / (ω : ℝ) := by positivity
  have ha := pi_div_lt_two_pi_div hω
  have hb := two_pi_div_lt_pi hω
  rw [piecewiseCounterexampleDeriv_eq_wrapPi]
  rcases lt_or_ge θ Real.pi with hlt | hge
  · have hwrap : wrapPi θ = θ := wrapPi_eq_self (by linarith) hlt
    have habs : 2 * Real.pi / (ω : ℝ) < |wrapPi θ| := by
      rw [hwrap, abs_of_pos (by linarith)]; exact h1
    rw [ite_eq_right (not_le.mpr (ha.trans habs)), ite_eq_right (not_le.mpr habs), hwrap]
  · have hwrap : wrapPi θ = θ - 2 * Real.pi := by
      simpa using wrapPi_eq_of_sub_mem_Ico (θ := θ) (k := 1)
        (by push_cast; linarith) (by push_cast; linarith)
    have habs : 2 * Real.pi / (ω : ℝ) < |wrapPi θ| := by
      rw [hwrap, abs_of_neg (by linarith)]; linarith
    rw [ite_eq_right (not_le.mpr (ha.trans habs)), ite_eq_right (not_le.mpr habs),
      sin_int_mul_wrapPi]

private lemma piecewiseCounterexampleDeriv_eq_outer_near_neg_pi {ω : ℤ} (hω : 3 ≤ ω) {θ : ℝ}
    (h1 : -2 * Real.pi + 2 * Real.pi / (ω : ℝ) < θ) (h2 : θ < -(2 * Real.pi / (ω : ℝ))) :
    piecewiseCounterexampleDeriv ω θ = -(ω : ℝ) * Real.sin ((ω : ℝ) * θ) := by
  have hωpos : (0 : ℝ) < ω := by positivity
  have hb0 : 0 < 2 * Real.pi / (ω : ℝ) := by positivity
  have ha := pi_div_lt_two_pi_div hω
  have hb := two_pi_div_lt_pi hω
  rw [piecewiseCounterexampleDeriv_eq_wrapPi]
  rcases le_or_gt (-Real.pi) θ with hge | hlt
  · have hwrap : wrapPi θ = θ := wrapPi_eq_self hge (by linarith)
    have habs : 2 * Real.pi / (ω : ℝ) < |wrapPi θ| := by
      rw [hwrap, abs_of_neg (by linarith)]; linarith
    rw [ite_eq_right (not_le.mpr (ha.trans habs)), ite_eq_right (not_le.mpr habs), hwrap]
  · have hwrap : wrapPi θ = θ + 2 * Real.pi := by
      have := wrapPi_eq_of_sub_mem_Ico (θ := θ) (k := -1)
        (by push_cast; linarith) (by push_cast; linarith)
      push_cast at this; linarith
    have habs : 2 * Real.pi / (ω : ℝ) < |wrapPi θ| := by
      rw [hwrap, abs_of_pos (by linarith)]; linarith
    rw [ite_eq_right (not_le.mpr (ha.trans habs)), ite_eq_right (not_le.mpr habs),
      sin_int_mul_wrapPi]

private lemma piecewiseCounterexampleDeriv_eq_inner_piece {ω : ℤ} (hω : 3 ≤ ω) :
    EqOn (piecewiseCounterexampleDeriv ω) (fun y ↦ (ω : ℝ) * Real.sin ((ω : ℝ) * y))
      (Icc (-(Real.pi / (ω : ℝ))) (Real.pi / (ω : ℝ))) := fun y hy ↦ by
  have hb := two_pi_div_lt_pi hω
  have ha := pi_div_lt_two_pi_div hω
  rw [piecewiseCounterexampleDeriv_eq_wrapPi,
    wrapPi_eq_self (by linarith [hy.1]) (by linarith [hy.2]), ite_eq_left (abs_le.mpr hy)]

private lemma piecewiseCounterexampleDeriv_eq_mid_pos_piece {ω : ℤ} (hω : 3 ≤ ω) :
    EqOn (piecewiseCounterexampleDeriv ω) (fun _ ↦ (0 : ℝ))
      (Icc (Real.pi / (ω : ℝ)) (2 * Real.pi / (ω : ℝ))) := fun y hy ↦ by
  have hωpos : (0 : ℝ) < ω := by positivity
  have ha0 : 0 < Real.pi / (ω : ℝ) := div_pos Real.pi_pos hωpos
  have hb := two_pi_div_lt_pi hω
  rw [piecewiseCounterexampleDeriv_eq_wrapPi,
    wrapPi_eq_self (by linarith [hy.1, Real.pi_pos]) (by linarith [hy.2])]
  rcases hy.1.eq_or_lt with rfl | hgt
  · rw [ite_eq_left (by rw [abs_of_pos ha0]), mul_pi_div_eq hω, Real.sin_pi, mul_zero]
  · rw [ite_eq_right (by rw [abs_of_pos (ha0.trans hgt)]; exact not_le.mpr hgt),
      ite_eq_left (by rw [abs_of_pos (ha0.trans hgt)]; exact hy.2)]

private lemma piecewiseCounterexampleDeriv_eq_mid_neg_piece {ω : ℤ} (hω : 3 ≤ ω) :
    EqOn (piecewiseCounterexampleDeriv ω) (fun _ ↦ (0 : ℝ))
      (Icc (-(2 * Real.pi / (ω : ℝ))) (-(Real.pi / (ω : ℝ)))) := fun y hy ↦ by
  have hωpos : (0 : ℝ) < ω := by positivity
  have ha0 : 0 < Real.pi / (ω : ℝ) := div_pos Real.pi_pos hωpos
  have hb := two_pi_div_lt_pi hω
  rw [piecewiseCounterexampleDeriv_eq_wrapPi,
    wrapPi_eq_self (by linarith [hy.1]) (by linarith [hy.2, Real.pi_pos])]
  rcases hy.2.eq_or_lt with rfl | hlt
  · rw [ite_eq_left (by rw [abs_neg, abs_of_pos ha0]), mul_neg, mul_pi_div_eq hω,
      Real.sin_neg, Real.sin_pi, neg_zero, mul_zero]
  · rw [ite_eq_right (by rw [abs_of_neg (by linarith)]; exact not_le.mpr (by linarith)),
      ite_eq_left (by rw [abs_of_neg (by linarith)]; linarith [hy.1])]

private lemma hasDerivAt_mul_sin (ω x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ ω * Real.sin (ω * y)) (ω ^ 2 * Real.cos (ω * x)) x := by
  have hd := (((hasDerivAt_id' x).const_mul ω).sin).const_mul ω
  exact hd.congr_deriv (by ring)

private lemma hasDerivAt_neg_mul_sin (ω x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ -ω * Real.sin (ω * y)) (-ω ^ 2 * Real.cos (ω * x)) x := by
  have hd := (((hasDerivAt_id' x).const_mul ω).sin).const_mul (-ω)
  exact hd.congr_deriv (by ring)

/-- At $\theta = 0$, `piecewiseCounterexample ω 0 = -1 / 2`. -/
theorem piecewiseCounterexample_zero {ω : ℤ} (hω : 3 ≤ ω) :
    piecewiseCounterexample ω 0 = -1 / 2 := by
  have hωpos : (0 : ℝ) < ω := by positivity
  rw [piecewiseCounterexample_eq_of_mem_Ico _ ⟨by linarith [Real.pi_pos], Real.pi_pos⟩]
  rw [ite_eq_left (by simpa using div_nonneg Real.pi_pos.le hωpos.le)]
  norm_num

/-- At $\theta = 3\pi/\omega$, `piecewiseCounterexample ω (3 * π / ω) = -1 / 2`. -/
theorem piecewiseCounterexample_three_pi_div {ω : ℤ} (hω : 3 ≤ ω) :
    piecewiseCounterexample ω (3 * Real.pi / ω) = -1 / 2 := by
  have hωpos : (0 : ℝ) < ω := by positivity
  have hω3 : (3 : ℝ) ≤ ω := by exact_mod_cast hω
  have h1 : 2 * Real.pi / (ω : ℝ) < 3 * Real.pi / (ω : ℝ) :=
    div_lt_div_of_pos_right (by linarith [Real.pi_pos]) hωpos
  have h2 : 3 * Real.pi / (ω : ℝ) < 2 * Real.pi - 2 * Real.pi / (ω : ℝ) := by
    rw [lt_sub_iff_add_lt]
    have hsum : 3 * Real.pi / (ω : ℝ) + 2 * Real.pi / (ω : ℝ) = 5 * Real.pi / (ω : ℝ) := by ring
    rw [hsum, div_lt_iff₀ hωpos]
    nlinarith [Real.pi_pos]
  rw [piecewiseCounterexample_eq_outer_near_pi hω h1 h2]
  have harg : (ω : ℝ) * (3 * Real.pi / (ω : ℝ)) = 3 * Real.pi := by
    field_simp [hωpos.ne']
  rw [harg, show (3 : ℝ) * Real.pi = Real.pi + 2 * Real.pi by ring,
    Real.cos_add_two_pi, Real.cos_pi]
  norm_num

private lemma hasDerivAt_glue {f f₁ f₂ : ℝ → ℝ} {c d δ : ℝ} (hδ : 0 < δ)
    (h1 : EqOn f f₁ (Ioc (c - δ) c)) (h2 : EqOn f f₂ (Ico c (c + δ)))
    (hd1 : HasDerivAt f₁ d c) (hd2 : HasDerivAt f₂ d c) (hfc : f c = f₁ c) :
    HasDerivAt f d c := by
  have hleft : HasDerivWithinAt f d (Iic c) c := by
    refine hd1.hasDerivWithinAt.congr_of_eventuallyEq ?_ hfc
    filter_upwards [inter_mem_nhdsWithin (Iic c)
      (Ioo_mem_nhds (a := c - δ) (b := c + δ) (by linarith) (by linarith))] with y
      ⟨hy_le, hy_gt, _⟩
    exact h1 ⟨hy_gt, hy_le⟩
  have hright : HasDerivWithinAt f d (Ici c) c := by
    refine hd2.hasDerivWithinAt.congr_of_eventuallyEq ?_ (h2 ⟨le_rfl, by linarith⟩)
    filter_upwards [inter_mem_nhdsWithin (Ici c)
      (Ioo_mem_nhds (a := c - δ) (b := c + δ) (by linarith) (by linarith))] with y
      ⟨hy_ge, _, hy_lt⟩
    exact h2 ⟨hy_ge, hy_lt⟩
  simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright

private lemma hasDerivAt_piecewiseCounterexample_of_mem_Ico {ω : ℤ} (hω : 3 ≤ ω) {t : ℝ}
    (ht : t ∈ Ico (-Real.pi) Real.pi) :
    HasDerivAt (piecewiseCounterexample ω) (piecewiseCounterexampleDeriv ω t) t := by
  obtain ⟨hωpos, ha0, hab, hbpi⟩ := piece_bounds hω
  let a : ℝ := Real.pi / (ω : ℝ)
  let b : ℝ := 2 * Real.pi / (ω : ℝ)
  have hwa : (ω : ℝ) * a = Real.pi := mul_pi_div_eq hω
  have hwb : (ω : ℝ) * b = 2 * Real.pi := mul_two_pi_div_eq hω
  have hd_inner : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ 1 / 2 - Real.cos ((ω : ℝ) * y))
      ((ω : ℝ) * Real.sin ((ω : ℝ) * x)) x := fun x ↦ by
    have hd := (((hasDerivAt_id' x).const_mul (ω : ℝ)).cos)
    exact ((hasDerivAt_const x (1 / 2)).sub hd).congr_deriv (by ring)
  have hd_outer : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ 1 / 2 + Real.cos ((ω : ℝ) * y))
      (-(ω : ℝ) * Real.sin ((ω : ℝ) * x)) x := fun x ↦ by
    have hd := (((hasDerivAt_id' x).const_mul (ω : ℝ)).cos)
    exact ((hasDerivAt_const x (1 / 2)).add hd).congr_deriv (by ring)
  have heq_inner : EqOn (piecewiseCounterexample ω) (fun y ↦ 1 / 2 - Real.cos ((ω : ℝ) * y))
      (Icc (-a) a) := fun y hy ↦ by
    rw [piecewiseCounterexample_eq_of_mem_Ico _ ⟨by linarith [hy.1], by linarith [hy.2]⟩,
      ite_eq_left (abs_le.mpr hy)]
  have heq_mid_pos : EqOn (piecewiseCounterexample ω) (fun _ ↦ (3 / 2 : ℝ)) (Icc a b) :=
    fun y hy ↦ by
      rw [piecewiseCounterexample_eq_of_mem_Ico _ ⟨by linarith [hy.1], by linarith [hy.2]⟩]
      rcases hy.1.eq_or_lt with rfl | hgt
      · rw [ite_eq_left (by rw [abs_of_pos ha0]), hwa, Real.cos_pi]; norm_num
      · rw [ite_eq_right (by rw [abs_of_pos (ha0.trans hgt)]; exact not_le.mpr hgt),
          ite_eq_left (by rw [abs_of_pos (ha0.trans hgt)]; exact hy.2)]
  have heq_mid_neg : EqOn (piecewiseCounterexample ω) (fun _ ↦ (3 / 2 : ℝ)) (Icc (-b) (-a)) :=
    fun y hy ↦ by
      rw [← piecewiseCounterexample_neg]
      exact heq_mid_pos ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have heq_outer_pos : EqOn (piecewiseCounterexample ω) (fun y ↦ 1 / 2 + Real.cos ((ω : ℝ) * y))
      (Ico b (2 * Real.pi - b)) := fun y hy ↦ by
    rcases hy.1.eq_or_lt with rfl | hgt
    · have h0 := heq_mid_pos ⟨hab.le, le_rfl⟩
      dsimp only at h0 ⊢
      rw [h0, hwb, Real.cos_two_pi]; norm_num
    · exact piecewiseCounterexample_eq_outer_near_pi hω hgt hy.2
  have heq_outer_neg : EqOn (piecewiseCounterexample ω) (fun y ↦ 1 / 2 + Real.cos ((ω : ℝ) * y))
      (Ioc (-2 * Real.pi + b) (-b)) := fun y hy ↦ by
    rcases hy.2.eq_or_lt with rfl | hlt
    · have h0 := heq_mid_neg ⟨le_rfl, (neg_lt_neg hab).le⟩
      dsimp only at h0 ⊢
      rw [h0, mul_neg, hwb, Real.cos_neg, Real.cos_two_pi]; norm_num
    · exact piecewiseCounterexample_eq_outer_near_neg_pi hω hy.1 hlt
  have hderiv_val : ∀ x ∈ Ico (-Real.pi) Real.pi,
      piecewiseCounterexampleDeriv ω x =
        if |x| ≤ a then (ω : ℝ) * Real.sin ((ω : ℝ) * x)
        else if |x| ≤ b then 0
        else -(ω : ℝ) * Real.sin ((ω : ℝ) * x) := fun x hx ↦ by
    rw [piecewiseCounterexampleDeriv_eq_wrapPi, wrapPi_eq_self hx.1 hx.2]
  rw [hderiv_val t ht]
  by_cases h1 : t < -b
  · rw [ite_eq_right (by rw [abs_of_neg (by linarith)]; exact not_le.mpr (by linarith)),
      ite_eq_right (by rw [abs_of_neg (by linarith)]; exact not_le.mpr (by linarith))]
    exact (hd_outer t).congr_of_eventuallyEq (Filter.eventually_of_mem
      (isOpen_Ioo.mem_nhds ⟨by linarith [ht.1, hbpi], h1⟩) fun y hy ↦
      piecewiseCounterexample_eq_outer_near_neg_pi hω hy.1 hy.2)
  push Not at h1
  rcases h1.eq_or_lt with rfl | h1'
  · rw [ite_eq_right (by rw [abs_neg, abs_of_pos (ha0.trans hab)]; exact not_le.mpr hab),
      ite_eq_left (by rw [abs_neg, abs_of_pos (ha0.trans hab)])]
    exact hasDerivAt_glue (δ := min (b - a) (2 * Real.pi - 2 * b))
      (lt_min (by linarith) (by linarith))
      (fun y hy ↦ heq_outer_neg ⟨by linarith [hy.1, min_le_right (b - a) (2 * Real.pi - 2 * b)],
        hy.2⟩)
      (fun y hy ↦ heq_mid_neg ⟨hy.1,
        by linarith [hy.2, min_le_left (b - a) (2 * Real.pi - 2 * b)]⟩)
      ((hd_outer (-b)).congr_deriv (by simp [mul_neg, hwb])) (hasDerivAt_const (-b) (3 / 2))
      (heq_outer_neg ⟨by linarith, le_rfl⟩)
  by_cases h2 : t < -a
  · rw [ite_eq_right (by rw [abs_of_neg (by linarith)]; exact not_le.mpr (by linarith)),
      ite_eq_left (by rw [abs_of_neg (by linarith)]; linarith)]
    exact (hasDerivAt_const t (3 / 2)).congr_of_eventuallyEq (Filter.eventually_of_mem
      (isOpen_Ioo.mem_nhds ⟨h1', h2⟩) fun y hy ↦ heq_mid_neg ⟨hy.1.le, hy.2.le⟩)
  push Not at h2
  rcases h2.eq_or_lt with rfl | h2'
  · rw [ite_eq_left (by rw [abs_neg, abs_of_pos ha0]), mul_neg, hwa, Real.sin_neg, Real.sin_pi,
      neg_zero, mul_zero]
    exact hasDerivAt_glue (δ := min (b - a) a) (lt_min (by linarith) ha0)
      (fun y hy ↦ heq_mid_neg ⟨by linarith [hy.1, min_le_left (b - a) a], hy.2⟩)
      (fun y hy ↦ heq_inner ⟨hy.1, by linarith [hy.2, min_le_right (b - a) a, ha0]⟩)
      (hasDerivAt_const (-a) (3 / 2)) ((hd_inner (-a)).congr_deriv (by simp [mul_neg, hwa]))
      (heq_mid_neg ⟨(neg_lt_neg hab).le, le_rfl⟩)
  by_cases h3 : t < a
  · rw [ite_eq_left (abs_le.mpr ⟨h2'.le, h3.le⟩)]
    exact (hd_inner t).congr_of_eventuallyEq (Filter.eventually_of_mem
      (isOpen_Ioo.mem_nhds ⟨h2', h3⟩) fun y hy ↦ heq_inner ⟨hy.1.le, hy.2.le⟩)
  push Not at h3
  rcases h3.eq_or_lt with rfl | h3'
  · rw [ite_eq_left (by rw [abs_of_pos ha0]), hwa, Real.sin_pi, mul_zero]
    exact hasDerivAt_glue (δ := min (b - a) a) (lt_min (by linarith) ha0)
      (fun y hy ↦ heq_inner ⟨by linarith [hy.1, min_le_right (b - a) a, ha0], hy.2⟩)
      (fun y hy ↦ heq_mid_pos ⟨hy.1, by linarith [hy.2, min_le_left (b - a) a]⟩)
      ((hd_inner a).congr_deriv (by simp [hwa])) (hasDerivAt_const a (3 / 2))
      (heq_inner ⟨by linarith, le_rfl⟩)
  by_cases h4 : t < b
  · rw [ite_eq_right (by rw [abs_of_pos (ha0.trans h3')]; exact not_le.mpr h3'),
      ite_eq_left (by rw [abs_of_pos (ha0.trans h3')]; exact h4.le)]
    exact (hasDerivAt_const t (3 / 2)).congr_of_eventuallyEq (Filter.eventually_of_mem
      (isOpen_Ioo.mem_nhds ⟨h3', h4⟩) fun y hy ↦ heq_mid_pos ⟨hy.1.le, hy.2.le⟩)
  push Not at h4
  rcases h4.eq_or_lt with rfl | h4'
  · rw [ite_eq_right (by rw [abs_of_pos (ha0.trans hab)]; exact not_le.mpr hab),
      ite_eq_left (by rw [abs_of_pos (ha0.trans hab)])]
    exact hasDerivAt_glue (δ := min (b - a) (2 * Real.pi - 2 * b))
      (lt_min (by linarith) (by linarith))
      (fun y hy ↦ heq_mid_pos ⟨by linarith [hy.1, min_le_left (b - a) (2 * Real.pi - 2 * b)],
        hy.2⟩)
      (fun y hy ↦ heq_outer_pos ⟨hy.1,
        by linarith [hy.2, min_le_right (b - a) (2 * Real.pi - 2 * b)]⟩)
      (hasDerivAt_const b (3 / 2)) ((hd_outer b).congr_deriv (by simp [hwb]))
      (heq_mid_pos ⟨hab.le, le_rfl⟩)
  · have ht_pos : 0 < t := (ha0.trans hab).trans h4'
    have hta : ¬ |t| ≤ a := by rw [abs_of_pos ht_pos]; exact not_le.mpr (hab.trans h4')
    have htb : ¬ |t| ≤ b := by rw [abs_of_pos ht_pos]; exact not_le.mpr h4'
    rw [ite_eq_right hta, ite_eq_right htb]
    exact (hd_outer t).congr_of_eventuallyEq (Filter.eventually_of_mem
      (isOpen_Ioo.mem_nhds ⟨h4', by linarith [ht.2, hbpi]⟩) fun y hy ↦
      piecewiseCounterexample_eq_outer_near_pi hω hy.1 hy.2)

/-- Pointwise differentiability of `piecewiseCounterexample ω` everywhere on $\mathbb{R}$ with
explicit derivative `piecewiseCounterexampleDeriv ω`. -/
theorem hasDerivAt_piecewiseCounterexample {ω : ℤ} (hω : 3 ≤ ω) (θ : ℝ) :
    HasDerivAt (piecewiseCounterexample ω) (piecewiseCounterexampleDeriv ω θ) θ := by
  set t := wrapPi θ
  set k : ℤ := ⌊(θ + Real.pi) / (2 * Real.pi)⌋
  have hθ : θ = t + k * (2 * Real.pi) := by dsimp [t, k, wrapPi]; ring
  have hper := periodic_piecewiseCounterexample ω
  have hshift : (fun x ↦ piecewiseCounterexample ω (x - k * (2 * Real.pi))) =
      piecewiseCounterexample ω := by
    ext x
    simpa [sub_eq_add_neg] using hper.sub_int_mul_eq k
  have hsub : θ - k * (2 * Real.pi) = t := by linarith
  have hbase : HasDerivAt (piecewiseCounterexample ω) (piecewiseCounterexampleDeriv ω t)
      (θ - k * (2 * Real.pi)) := by
    rw [hsub]
    exact hasDerivAt_piecewiseCounterexample_of_mem_Ico hω (wrapPi_mem_Ico θ)
  have hhd := hbase.comp_sub_const θ (k * (2 * Real.pi))
  rw [hshift] at hhd
  have hp := (periodic_piecewiseCounterexampleDeriv ω).int_mul k t
  rw [← hθ] at hp
  simpa [hp] using hhd

/-- Global formula for `deriv (piecewiseCounterexample ω)`. -/
theorem deriv_piecewiseCounterexample {ω : ℤ} (hω : 3 ≤ ω) :
    deriv (piecewiseCounterexample ω) = piecewiseCounterexampleDeriv ω :=
  funext fun θ ↦ (hasDerivAt_piecewiseCounterexample hω θ).deriv

private lemma continuousOn_piecewiseCounterexampleDeriv {ω : ℤ} (hω : 3 ≤ ω) :
    Continuous (piecewiseCounterexampleDeriv ω) := by
  obtain ⟨_, ha0, hab, hbpi⟩ := piece_bounds hω
  let a : ℝ := Real.pi / (ω : ℝ)
  let b : ℝ := 2 * Real.pi / (ω : ℝ)
  have hwb : (ω : ℝ) * b = 2 * Real.pi := mul_two_pi_div_eq hω
  let δ := (Real.pi - b) / 2
  have hδ : 0 < δ := by dsimp [δ, b]; linarith
  have heq_neg_outer : EqOn (piecewiseCounterexampleDeriv ω)
      (fun x ↦ -(ω : ℝ) * Real.sin ((ω : ℝ) * x)) (Icc (-Real.pi - δ) (-b)) := fun y hy ↦ by
    rcases hy.2.eq_or_lt with rfl | hlt
    · have h0 := piecewiseCounterexampleDeriv_eq_mid_neg_piece hω ⟨le_rfl, (neg_lt_neg hab).le⟩
      dsimp only at h0 ⊢
      rw [h0, mul_neg, hwb, Real.sin_neg, Real.sin_two_pi, neg_zero, mul_zero]
    · exact piecewiseCounterexampleDeriv_eq_outer_near_neg_pi hω
        (by dsimp [δ, b] at *; linarith [hy.1]) hlt
  have heq_pos_outer : EqOn (piecewiseCounterexampleDeriv ω)
      (fun x ↦ -(ω : ℝ) * Real.sin ((ω : ℝ) * x)) (Icc b (Real.pi + δ)) := fun y hy ↦ by
    rcases hy.1.eq_or_lt with rfl | hgt
    · have h0 := piecewiseCounterexampleDeriv_eq_mid_pos_piece hω ⟨hab.le, le_rfl⟩
      dsimp only at h0 ⊢
      rw [h0, hwb, Real.sin_two_pi, mul_zero]
    · exact piecewiseCounterexampleDeriv_eq_outer_near_pi hω hgt
        (by dsimp [δ, b] at *; linarith [hy.2])
  have hc1 : ContinuousOn (piecewiseCounterexampleDeriv ω) (Icc (-Real.pi - δ) (-b)) :=
    (by fun_prop : Continuous fun x : ℝ ↦ -(ω : ℝ) * Real.sin ((ω : ℝ) * x)).continuousOn.congr
      heq_neg_outer
  have hc2 : ContinuousOn (piecewiseCounterexampleDeriv ω) (Icc (-b) (-a)) :=
    continuousOn_const.congr (piecewiseCounterexampleDeriv_eq_mid_neg_piece hω)
  have hc3 : ContinuousOn (piecewiseCounterexampleDeriv ω) (Icc (-a) a) :=
    (by fun_prop : Continuous fun x : ℝ ↦ (ω : ℝ) * Real.sin ((ω : ℝ) * x)).continuousOn.congr
      (piecewiseCounterexampleDeriv_eq_inner_piece hω)
  have hc4 : ContinuousOn (piecewiseCounterexampleDeriv ω) (Icc a b) :=
    continuousOn_const.congr (piecewiseCounterexampleDeriv_eq_mid_pos_piece hω)
  have hc5 : ContinuousOn (piecewiseCounterexampleDeriv ω) (Icc b (Real.pi + δ)) :=
    (by fun_prop : Continuous fun x : ℝ ↦ -(ω : ℝ) * Real.sin ((ω : ℝ) * x)).continuousOn.congr
      heq_pos_outer
  have hc12 : ContinuousOn (piecewiseCounterexampleDeriv ω) (Icc (-Real.pi - δ) (-a)) := by
    rw [← Icc_union_Icc_eq_Icc (b := -b) (by dsimp [δ, b]; linarith) (neg_le_neg hab.le)]
    exact hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc
  have hc123 : ContinuousOn (piecewiseCounterexampleDeriv ω) (Icc (-Real.pi - δ) a) := by
    rw [← Icc_union_Icc_eq_Icc (b := -a) (by dsimp [δ, b]; linarith) (by linarith)]
    exact hc12.union_of_isClosed hc3 isClosed_Icc isClosed_Icc
  have hc1234 : ContinuousOn (piecewiseCounterexampleDeriv ω) (Icc (-Real.pi - δ) b) := by
    rw [← Icc_union_Icc_eq_Icc (b := a) (by dsimp [δ, b]; linarith) hab.le]
    exact hc123.union_of_isClosed hc4 isClosed_Icc isClosed_Icc
  have hball :
      ContinuousOn (piecewiseCounterexampleDeriv ω) (Icc (-Real.pi - δ) (Real.pi + δ)) := by
    rw [← Icc_union_Icc_eq_Icc (b := b) (by dsimp [δ, b]; linarith)
      (by dsimp [δ, b]; linarith)]
    exact hc1234.union_of_isClosed hc5 isClosed_Icc isClosed_Icc
  rw [continuous_iff_continuousAt]
  intro θ
  set t := wrapPi θ
  set k : ℤ := ⌊(θ + Real.pi) / (2 * Real.pi)⌋
  have ht := wrapPi_mem_Ico θ
  have hcat : ContinuousAt (piecewiseCounterexampleDeriv ω) t :=
    hball.continuousAt (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))
  have hshift : (fun x ↦ piecewiseCounterexampleDeriv ω (x - k * (2 * Real.pi))) =
      piecewiseCounterexampleDeriv ω := by
    ext x
    simpa [sub_eq_add_neg] using (periodic_piecewiseCounterexampleDeriv ω).sub_int_mul_eq k
  rw [← hshift]
  have hsub : θ - k * (2 * Real.pi) = t := by dsimp [t, k, wrapPi]; ring
  rw [← hsub] at hcat
  exact hcat.comp (f := fun x ↦ x - k * (2 * Real.pi))
    (continuousAt_id.sub continuousAt_const)

/-- `piecewiseCounterexample ω` is globally $C^1$ on $\mathbb{R}$ when $\omega \ge 3$ is an
integer. -/
theorem contDiff_one_piecewiseCounterexample {ω : ℤ} (hω : 3 ≤ ω) :
    ContDiff ℝ 1 (piecewiseCounterexample ω) := by
  rw [contDiff_one_iff_deriv, deriv_piecewiseCounterexample hω]
  exact ⟨fun θ ↦ (hasDerivAt_piecewiseCounterexample hω θ).differentiableAt,
    continuousOn_piecewiseCounterexampleDeriv hω⟩

private lemma hasDerivWithinAt_right_piecewiseCounterexampleDeriv_of_mem_Ico {ω : ℤ} (hω : 3 ≤ ω)
    {t : ℝ} (ht : t ∈ Ico (-Real.pi) Real.pi) :
    ∃ d : ℝ, |d| ≤ (ω : ℝ) ^ 2 ∧
      HasDerivWithinAt (piecewiseCounterexampleDeriv ω) d (Ici t) t := by
  obtain ⟨_, ha0, hab, hbpi⟩ := piece_bounds hω
  let a : ℝ := Real.pi / (ω : ℝ)
  let b : ℝ := 2 * Real.pi / (ω : ℝ)
  have hwb : (ω : ℝ) * b = 2 * Real.pi := mul_two_pi_div_eq hω
  have hbound_cos : ∀ x : ℝ, |(ω : ℝ) ^ 2 * Real.cos ((ω : ℝ) * x)| ≤ (ω : ℝ) ^ 2 := fun x ↦ by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)
  have hbound_ncos : ∀ x : ℝ, |-(ω : ℝ) ^ 2 * Real.cos ((ω : ℝ) * x)| ≤ (ω : ℝ) ^ 2 :=
    fun x ↦ by simpa [abs_mul, abs_neg] using hbound_cos x
  by_cases h1 : t < -b
  · refine ⟨-(ω : ℝ) ^ 2 * Real.cos ((ω : ℝ) * t), hbound_ncos t,
      ((hasDerivAt_neg_mul_sin ω t).congr_of_eventuallyEq ?_).hasDerivWithinAt⟩
    filter_upwards [Ioo_mem_nhds (a := -2 * Real.pi + b) (b := -b)
      (by linarith [ht.1, hbpi]) h1] with y hy
    exact piecewiseCounterexampleDeriv_eq_outer_near_neg_pi hω hy.1 hy.2
  push Not at h1
  by_cases h2 : t < -a
  · refine ⟨0, by simp [sq_nonneg],
      (hasDerivWithinAt_const t (Ici t) 0).congr_of_eventuallyEq ?_ ?_⟩
    · filter_upwards [inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds h2)] with y ⟨hy1, hy2⟩
      exact piecewiseCounterexampleDeriv_eq_mid_neg_piece hω ⟨h1.trans hy1, hy2.le⟩
    · exact piecewiseCounterexampleDeriv_eq_mid_neg_piece hω ⟨h1, h2.le⟩
  push Not at h2
  by_cases h3 : t < a
  · refine ⟨(ω : ℝ) ^ 2 * Real.cos ((ω : ℝ) * t), hbound_cos t,
      (hasDerivAt_mul_sin ω t).hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_⟩
    · filter_upwards [inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds h3)] with y ⟨hy1, hy2⟩
      exact piecewiseCounterexampleDeriv_eq_inner_piece hω ⟨h2.trans hy1, hy2.le⟩
    · exact piecewiseCounterexampleDeriv_eq_inner_piece hω ⟨h2, h3.le⟩
  push Not at h3
  by_cases h4 : t < b
  · refine ⟨0, by simp [sq_nonneg],
      (hasDerivWithinAt_const t (Ici t) 0).congr_of_eventuallyEq ?_ ?_⟩
    · filter_upwards [inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds h4)] with y ⟨hy1, hy2⟩
      exact piecewiseCounterexampleDeriv_eq_mid_pos_piece hω ⟨h3.trans hy1, hy2.le⟩
    · exact piecewiseCounterexampleDeriv_eq_mid_pos_piece hω ⟨h3, h4.le⟩
  push Not at h4
  · refine ⟨-(ω : ℝ) ^ 2 * Real.cos ((ω : ℝ) * t), hbound_ncos t,
      (hasDerivAt_neg_mul_sin ω t).hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_⟩
    · filter_upwards [inter_mem_nhdsWithin (Ici t)
        (Iio_mem_nhds (lt_trans ht.2 (by linarith : Real.pi < 2 * Real.pi - b)))] with y ⟨hy1, hy2⟩
      rcases (h4.trans hy1).eq_or_lt with heq | hgt
      · rw [← heq, piecewiseCounterexampleDeriv_eq_mid_pos_piece hω ⟨hab.le, le_rfl⟩,
          hwb, Real.sin_two_pi, mul_zero]
      · exact piecewiseCounterexampleDeriv_eq_outer_near_pi hω hgt hy2
    · rcases h4.eq_or_lt with rfl | hgt
      · rw [piecewiseCounterexampleDeriv_eq_mid_pos_piece hω ⟨hab.le, le_rfl⟩,
          hwb, Real.sin_two_pi, mul_zero]
      · exact piecewiseCounterexampleDeriv_eq_outer_near_pi hω hgt (by linarith [ht.2, hbpi])

/-- `deriv (piecewiseCounterexample ω)` is globally $\omega^2$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_deriv_piecewiseCounterexample {ω : ℤ} (hω : 3 ≤ ω) :
    LipschitzWith ((ω : ℝ) ^ 2).toNNReal (deriv (piecewiseCounterexample ω)) := by
  rw [deriv_piecewiseCounterexample hω]
  have hcont : Continuous (piecewiseCounterexampleDeriv ω) :=
    continuousOn_piecewiseCounterexampleDeriv hω
  have hright : ∀ x : ℝ, ∃ d : ℝ, |d| ≤ (ω : ℝ) ^ 2 ∧
      HasDerivWithinAt (piecewiseCounterexampleDeriv ω) d (Ici x) x := by
    intro x
    set t := wrapPi x
    set k : ℤ := ⌊(x + Real.pi) / (2 * Real.pi)⌋
    obtain ⟨d, hd_le, hd⟩ := hasDerivWithinAt_right_piecewiseCounterexampleDeriv_of_mem_Ico hω
      (wrapPi_mem_Ico x)
    refine ⟨d, hd_le, ?_⟩
    have hshift : (fun y ↦ piecewiseCounterexampleDeriv ω (y - k * (2 * Real.pi))) =
        piecewiseCounterexampleDeriv ω := by
      ext y
      simpa [sub_eq_add_neg] using (periodic_piecewiseCounterexampleDeriv ω).sub_int_mul_eq k
    have hsub : x - k * (2 * Real.pi) = wrapPi x := by dsimp [k, wrapPi]; ring
    rw [← hsub] at hd
    have hmaps' : MapsTo (fun y ↦ y - k * (2 * Real.pi)) (Ici x) (Ici (x - k * (2 * Real.pi))) :=
      fun y hy ↦ by change x ≤ y at hy; change x - k * (2 * Real.pi) ≤ y - _; linarith
    have hd_comp := hd.comp x ((hasDerivAt_id' x).sub_const
      (k * (2 * Real.pi))).hasDerivWithinAt hmaps'
    simpa [Function.comp_def, hshift] using hd_comp
  choose vR hvR_le hvR_deriv using hright
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm, dist_comm x y]
    exact this y x (le_of_not_ge hxy)
  have hmv := norm_image_sub_le_of_norm_deriv_right_le_segment hcont.continuousOn
    (fun z _ ↦ hvR_deriv z) (fun z _ ↦ by simpa [Real.norm_eq_abs] using hvR_le z) y
    ⟨hxy, le_rfl⟩
  rw [Real.dist_eq, abs_sub_comm]
  calc |piecewiseCounterexampleDeriv ω y - piecewiseCounterexampleDeriv ω x|
      ≤ (ω : ℝ) ^ 2 * (y - x) := by simpa [Real.norm_eq_abs] using hmv
    _ = (((ω : ℝ) ^ 2).toNNReal : ℝ) * dist x y := by
        rw [Real.coe_toNNReal _ (sq_nonneg _), Real.dist_eq, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr hxy)]

/-- `deriv (piecewiseCounterexample ω)` is absolutely continuous on every compact interval
$[a, b] \subseteq \mathbb{R}$. -/
theorem absolutelyContinuousOnInterval_deriv_piecewiseCounterexample {ω : ℤ} (hω : 3 ≤ ω)
    (a b : ℝ) : AbsolutelyContinuousOnInterval (deriv (piecewiseCounterexample ω)) a b :=
  (lipschitzWith_deriv_piecewiseCounterexample hω).lipschitzOnWith.absolutelyContinuousOnInterval

/-- The knot set `piecewiseCounterexampleKnots ω` is countable (discrete). -/
theorem countable_piecewiseCounterexampleKnots (ω : ℝ) :
    (piecewiseCounterexampleKnots ω).Countable := by
  let S : Set ℝ := {-2 * Real.pi / ω, -Real.pi / ω, Real.pi / ω, 2 * Real.pi / ω}
  have hS : S.Finite := by simp [S]
  have hsub : piecewiseCounterexampleKnots ω ⊆
      ⋃ k : ℤ, (fun t : ℝ ↦ t + 2 * Real.pi * k) '' S := by
    intro θ hθ
    rw [piecewiseCounterexampleKnots_def, mem_ofPred_eq] at hθ
    rw [mem_iUnion]
    refine ⟨⌊(θ + Real.pi) / (2 * Real.pi)⌋, wrapPi θ, ?_, by dsimp [wrapPi]; ring⟩
    rcases hθ with h1 | h2
    · rcases abs_eq (by exact (abs_nonneg _).trans_eq h1) |>.mp h1 with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl (by dsimp [wrapPi]; rw [h, neg_div]))
    · rcases abs_eq (by exact (abs_nonneg _).trans_eq h2) |>.mp h2 with h | h
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inl (by dsimp [wrapPi]; rw [h]; ring)
  exact (Set.countable_iUnion fun k ↦ (hS.image _).countable).mono hsub

/-- Almost every $\theta \in \mathbb{R}$ avoids `piecewiseCounterexampleKnots ω`. -/
theorem ae_notMem_piecewiseCounterexampleKnots (ω : ℝ) :
    ∀ᵐ θ : ℝ ∂volume, θ ∉ piecewiseCounterexampleKnots ω :=
  measure_eq_zero_iff_ae_notMem.mp ((countable_piecewiseCounterexampleKnots ω).measure_zero volume)

/-- Off `piecewiseCounterexampleKnots ω`, `deriv (piecewiseCounterexample ω)` is differentiable
with derivative `piecewiseCounterexampleSecondDeriv ω θ`. -/
theorem hasDerivAt_deriv_piecewiseCounterexample_of_notMem {ω : ℤ} (hω : 3 ≤ ω) {θ : ℝ}
    (hθ : θ ∉ piecewiseCounterexampleKnots ω) :
    HasDerivAt (deriv (piecewiseCounterexample ω))
      (piecewiseCounterexampleSecondDeriv ω θ) θ := by
  rw [deriv_piecewiseCounterexample hω]
  set t := wrapPi θ
  set k : ℤ := ⌊(θ + Real.pi) / (2 * Real.pi)⌋
  have hshift : (fun y ↦ piecewiseCounterexampleDeriv ω (y - k * (2 * Real.pi))) =
      piecewiseCounterexampleDeriv ω := by
    ext y
    simpa [sub_eq_add_neg] using (periodic_piecewiseCounterexampleDeriv ω).sub_int_mul_eq k
  obtain ⟨_, ha0, _, hbpi⟩ := piece_bounds hω
  let a : ℝ := Real.pi / (ω : ℝ)
  let b : ℝ := 2 * Real.pi / (ω : ℝ)
  have hb0 : 0 < b := lt_trans ha0 (pi_div_lt_two_pi_div hω)
  have hne : |t| ≠ a ∧ |t| ≠ b := by
    rw [piecewiseCounterexampleKnots_def, mem_ofPred_eq, not_or] at hθ
    exact hθ
  have ht := wrapPi_mem_Ico θ
  have ht_deriv : HasDerivAt (piecewiseCounterexampleDeriv ω)
      (piecewiseCounterexampleSecondDeriv ω t) t := by
    rw [piecewiseCounterexampleSecondDeriv_eq_wrapPi, wrapPi_eq_self ht.1 ht.2]
    rcases lt_or_gt_of_ne hne.1 with hlt_a | hgt_a
    · rw [ite_eq_left hlt_a]
      exact (hasDerivAt_mul_sin ω t).congr_of_eventuallyEq (Filter.eventually_of_mem
        (isOpen_Ioo.mem_nhds (abs_lt.mp hlt_a)) fun y hy ↦
          piecewiseCounterexampleDeriv_eq_inner_piece hω ⟨hy.1.le, hy.2.le⟩)
    · rw [ite_eq_right (not_lt_of_gt hgt_a)]
      rcases lt_or_gt_of_ne hne.2 with hlt_b | hgt_b
      · rw [ite_eq_left hlt_b.le]
        have ht0 : t ≠ 0 := by intro h0; rw [h0, abs_zero] at hgt_a; linarith
        rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
        · have ht_abs := abs_of_neg ht_neg
          have hneg : t ∈ Ioo (-b) (-a) := ⟨by linarith, by linarith⟩
          exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (Filter.eventually_of_mem
            (isOpen_Ioo.mem_nhds hneg) fun y hy ↦
              piecewiseCounterexampleDeriv_eq_mid_neg_piece hω ⟨hy.1.le, hy.2.le⟩)
        · have ht_abs := abs_of_pos ht_pos
          have hpos : t ∈ Ioo a b := ⟨by linarith, by linarith⟩
          exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (Filter.eventually_of_mem
            (isOpen_Ioo.mem_nhds hpos) fun y hy ↦
              piecewiseCounterexampleDeriv_eq_mid_pos_piece hω ⟨hy.1.le, hy.2.le⟩)
      · rw [ite_eq_right (not_le_of_gt hgt_b)]
        have ht0 : t ≠ 0 := by intro h0; rw [h0, abs_zero] at hgt_b; linarith
        rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
        · have ht_abs := abs_of_neg ht_neg
          have hneg : t ∈ Ioo (-2 * Real.pi + b) (-b) :=
            ⟨by linarith [ht.1, hbpi], by linarith⟩
          exact (hasDerivAt_neg_mul_sin ω t).congr_of_eventuallyEq (Filter.eventually_of_mem
            (isOpen_Ioo.mem_nhds hneg) fun y hy ↦
              piecewiseCounterexampleDeriv_eq_outer_near_neg_pi hω hy.1 hy.2)
        · have ht_abs := abs_of_pos ht_pos
          have hpos : t ∈ Ioo b (2 * Real.pi - b) :=
            ⟨by linarith, by linarith [ht.2, hbpi]⟩
          exact (hasDerivAt_neg_mul_sin ω t).congr_of_eventuallyEq (Filter.eventually_of_mem
            (isOpen_Ioo.mem_nhds hpos) fun y hy ↦
              piecewiseCounterexampleDeriv_eq_outer_near_pi hω hy.1 hy.2)
  have hsub : θ - k * (2 * Real.pi) = t := by dsimp [t, k, wrapPi]; ring
  have hbase : HasDerivAt (piecewiseCounterexampleDeriv ω)
      (piecewiseCounterexampleSecondDeriv ω t) (θ - k * (2 * Real.pi)) := by
    rw [hsub]; exact ht_deriv
  have hcomp := hbase.comp_sub_const θ (k * (2 * Real.pi))
  rw [hshift] at hcomp
  have hg_eq : piecewiseCounterexampleSecondDeriv ω t =
      piecewiseCounterexampleSecondDeriv ω θ := by
    simp only [piecewiseCounterexampleSecondDeriv_eq_wrapPi, show wrapPi t = t from
      wrapPi_eq_self ht.1 ht.2, t]
  simpa [hg_eq] using hcomp

/-- Almost everywhere, `deriv (deriv (piecewiseCounterexample ω))` equals
`piecewiseCounterexampleSecondDeriv ω`. -/
theorem ae_deriv_deriv_piecewiseCounterexample {ω : ℤ} (hω : 3 ≤ ω) :
    deriv (deriv (piecewiseCounterexample ω)) =ᵐ[volume]
      piecewiseCounterexampleSecondDeriv ω := by
  filter_upwards [ae_notMem_piecewiseCounterexampleKnots ω] with θ hθ
  exact (hasDerivAt_deriv_piecewiseCounterexample_of_notMem hω hθ).deriv

/-- On the inner region $|t| < \pi/\omega$, `g + ω^2 u_* = ω^2 / 2`. -/
theorem piecewiseCounterexampleSecondDeriv_add_sq_mul_inner {ω : ℤ} {θ : ℝ}
    (hθ : |θ - 2 * Real.pi * ⌊(θ + Real.pi) / (2 * Real.pi)⌋| < Real.pi / ω) :
    piecewiseCounterexampleSecondDeriv ω θ + (ω : ℝ) ^ 2 * piecewiseCounterexample ω θ =
      (ω : ℝ) ^ 2 / 2 := by
  change |wrapPi θ| < Real.pi / (ω : ℝ) at hθ
  rw [piecewiseCounterexampleSecondDeriv_eq_wrapPi, piecewiseCounterexample_eq_wrapPi,
    ite_eq_left hθ, ite_eq_left hθ.le]
  ring

/-- On the middle region $\pi/\omega < |t| \le 2\pi/\omega$, `g + ω^2 u_* = 3 * ω^2 / 2`. -/
theorem piecewiseCounterexampleSecondDeriv_add_sq_mul_middle {ω : ℤ} {θ : ℝ}
    (h1 : Real.pi / ω < |θ - 2 * Real.pi * ⌊(θ + Real.pi) / (2 * Real.pi)⌋|)
    (h2 : |θ - 2 * Real.pi * ⌊(θ + Real.pi) / (2 * Real.pi)⌋| ≤ 2 * Real.pi / ω) :
    piecewiseCounterexampleSecondDeriv ω θ + (ω : ℝ) ^ 2 * piecewiseCounterexample ω θ =
      3 * (ω : ℝ) ^ 2 / 2 := by
  change Real.pi / (ω : ℝ) < |wrapPi θ| at h1
  change |wrapPi θ| ≤ 2 * Real.pi / (ω : ℝ) at h2
  rw [piecewiseCounterexampleSecondDeriv_eq_wrapPi, piecewiseCounterexample_eq_wrapPi,
    ite_eq_right (not_lt_of_gt h1), ite_eq_left h2, ite_eq_right (not_le_of_gt h1), ite_eq_left h2]
  ring

/-- On the outer region $2\pi/\omega < |t|$, `g + ω^2 u_* = ω^2 / 2`. -/
theorem piecewiseCounterexampleSecondDeriv_add_sq_mul_outer {ω : ℤ} (hω : 3 ≤ ω) {θ : ℝ}
    (hθ : 2 * Real.pi / ω < |θ - 2 * Real.pi * ⌊(θ + Real.pi) / (2 * Real.pi)⌋|) :
    piecewiseCounterexampleSecondDeriv ω θ + (ω : ℝ) ^ 2 * piecewiseCounterexample ω θ =
      (ω : ℝ) ^ 2 / 2 := by
  change 2 * Real.pi / (ω : ℝ) < |wrapPi θ| at hθ
  have hab := pi_div_lt_two_pi_div hω
  have ha_lt : Real.pi / (ω : ℝ) < |wrapPi θ| := lt_trans hab hθ
  rw [piecewiseCounterexampleSecondDeriv_eq_wrapPi, piecewiseCounterexample_eq_wrapPi,
    ite_eq_right (not_lt_of_gt ha_lt), ite_eq_right (not_le_of_gt hθ),
    ite_eq_right (not_le_of_gt ha_lt), ite_eq_right (not_le_of_gt hθ)]
  ring

/-- Globally on $\mathbb{R}$, `piecewiseCounterexampleSecondDeriv ω θ + ω^2 * u_* θ ≥ ω^2 / 2`. -/
theorem half_sq_le_piecewiseCounterexampleSecondDeriv_add_sq_mul {ω : ℤ} (hω : 3 ≤ ω) (θ : ℝ) :
    (ω : ℝ) ^ 2 / 2 ≤
      piecewiseCounterexampleSecondDeriv ω θ + (ω : ℝ) ^ 2 * piecewiseCounterexample ω θ := by
  have hωpos : (0 : ℝ) < ω := by positivity
  by_cases h1 : |wrapPi θ| < Real.pi / (ω : ℝ)
  · rw [piecewiseCounterexampleSecondDeriv_add_sq_mul_inner h1]
  push Not at h1
  by_cases h2 : |wrapPi θ| ≤ 2 * Real.pi / (ω : ℝ)
  · rcases h1.eq_or_lt with heq | hgt
    · rw [piecewiseCounterexampleSecondDeriv_eq_wrapPi, piecewiseCounterexample_eq_wrapPi,
        ite_eq_right heq.le.not_gt, ite_eq_left h2, ite_eq_left heq.symm.le]
      have hcos : Real.cos ((ω : ℝ) * wrapPi θ) = -1 := by
        rcases abs_eq (div_nonneg Real.pi_pos.le hωpos.le) |>.mp heq.symm with hw | hw
        · rw [hw, mul_pi_div_eq hω, Real.cos_pi]
        · rw [hw, mul_neg, mul_pi_div_eq hω, Real.cos_neg, Real.cos_pi]
      rw [hcos]
      nlinarith [sq_nonneg (ω : ℝ)]
    · rw [piecewiseCounterexampleSecondDeriv_add_sq_mul_middle hgt h2]
      nlinarith [sq_nonneg (ω : ℝ)]
  · push Not at h2
    rw [piecewiseCounterexampleSecondDeriv_add_sq_mul_outer hω h2]

/-- Off `piecewiseCounterexampleKnots ω`, the classical second derivative satisfies
$u_*''(\theta) + \omega^2 u_*(\theta) \ge \omega^2 / 2 > 0$. -/
theorem half_sq_le_deriv_deriv_piecewiseCounterexample_add_sq_mul {ω : ℤ} (hω : 3 ≤ ω) {θ : ℝ}
    (hθ : θ ∉ piecewiseCounterexampleKnots ω) :
    (ω : ℝ) ^ 2 / 2 ≤
      deriv (deriv (piecewiseCounterexample ω)) θ + (ω : ℝ) ^ 2 * piecewiseCounterexample ω θ := by
  rw [(hasDerivAt_deriv_piecewiseCounterexample_of_notMem hω hθ).deriv]
  exact half_sq_le_piecewiseCounterexampleSecondDeriv_add_sq_mul hω θ

/-- Reflection symmetry around $\pi/2$ for $\omega = 3$:
$u_*(\pi/2 + \theta) = u_*(\pi/2 - \theta)$ for all $\theta \in \mathbb{R}$. -/
theorem piecewiseCounterexample_three_pi_div_two_symm (θ : ℝ) :
    piecewiseCounterexample 3 (Real.pi / 2 + θ) =
      piecewiseCounterexample 3 (Real.pi / 2 - θ) := by
  have hpi_sub :
      ∀ x : ℝ, piecewiseCounterexample 3 (Real.pi - x) = piecewiseCounterexample 3 x := by
    suffices h0pi : ∀ x ∈ Icc (0 : ℝ) Real.pi,
        piecewiseCounterexample 3 (Real.pi - x) = piecewiseCounterexample 3 x by
      intro x
      set t := wrapPi x
      have ht := wrapPi_mem_Ico x
      have hx : x = t + ⌊(x + Real.pi) / (2 * Real.pi)⌋ * (2 * Real.pi) := by
        dsimp [t, wrapPi]; ring
      have hp := periodic_piecewiseCounterexample 3
      have hL : piecewiseCounterexample 3 (Real.pi - x) =
          piecewiseCounterexample 3 (Real.pi - t) := by
        have heq : Real.pi - t = (Real.pi - x) +
            (⌊(x + Real.pi) / (2 * Real.pi)⌋ : ℤ) • (2 * Real.pi) := by
          rw [zsmul_eq_mul]; linarith
        rw [heq]
        exact (hp.zsmul _ (Real.pi - x)).symm
      have hR : piecewiseCounterexample 3 x = piecewiseCounterexample 3 t := by
        have heq : x = t + (⌊(x + Real.pi) / (2 * Real.pi)⌋ : ℤ) • (2 * Real.pi) := by
          rw [zsmul_eq_mul]; exact hx
        rw [heq]
        exact hp.zsmul _ t
      rw [hL, hR]
      rcases le_total 0 t with ht_nn | ht_np
      · exact h0pi t ⟨ht_nn, ht.2.le⟩
      · have hnt : -t ∈ Icc (0 : ℝ) Real.pi := ⟨by linarith, by linarith [ht.1]⟩
        have hstep := h0pi (-t) hnt
        have hper2 : piecewiseCounterexample 3 (Real.pi - t) =
            piecewiseCounterexample 3 (Real.pi + t) := by
          have hrew : Real.pi + t = -(Real.pi - t) + 2 * Real.pi := by ring
          rw [hrew, hp (-(Real.pi - t)), piecewiseCounterexample_neg]
        rw [hper2, show Real.pi + t = Real.pi - (-t) by ring, hstep, piecewiseCounterexample_neg]
    intro x hx
    rcases hx.1.eq_or_lt with rfl | hx_pos
    · simp only [sub_zero]
      have h31 := piecewiseCounterexample_zero (ω := 3) (by decide)
      have h32 := piecewiseCounterexample_three_pi_div (ω := 3) (by decide)
      norm_num at h31 h32
      linarith
    rcases hx.2.eq_or_lt with rfl | hx_lt
    · simp only [sub_self]
      have h31 := piecewiseCounterexample_zero (ω := 3) (by decide)
      have h32 := piecewiseCounterexample_three_pi_div (ω := 3) (by decide)
      norm_num at h31 h32
      linarith
    have hx_neg : Real.pi - x ∈ Ico (-Real.pi) Real.pi := ⟨by linarith [hx.2], by linarith⟩
    have hx_mem : x ∈ Ico (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos, hx.1], hx_lt⟩
    rw [piecewiseCounterexample_eq_of_mem_Ico _ hx_neg,
      piecewiseCounterexample_eq_of_mem_Ico _ hx_mem]
    have hnx : 0 ≤ Real.pi - x := by linarith [hx.2]
    rw [abs_of_nonneg hnx, abs_of_nonneg hx.1]
    have hcos : Real.cos ((3 : ℝ) * (Real.pi - x)) = -Real.cos ((3 : ℝ) * x) := by
      rw [show (3 : ℝ) * (Real.pi - x) = (Real.pi - 3 * x) + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_pi_sub]
    rcases lt_trichotomy x (Real.pi / 3) with hlt1 | rfl | hgt1
    · rw [ite_eq_right (by linarith [Real.pi_pos]), ite_eq_right (by linarith),
        ite_eq_left hlt1.le, hcos]
      ring
    · have heq : Real.pi - Real.pi / 3 = 2 * Real.pi / 3 := by ring
      rw [heq, ite_eq_right (by linarith [Real.pi_pos]), ite_eq_left le_rfl, ite_eq_left le_rfl]
      have hcos3 : Real.cos ((3 : ℝ) * (Real.pi / 3)) = -1 := by
        rw [show (3 : ℝ) * (Real.pi / 3) = Real.pi by ring, Real.cos_pi]
      rw [hcos3]; norm_num
    · rcases lt_trichotomy x (2 * Real.pi / 3) with hlt2 | rfl | hgt2
      · rw [ite_eq_right (by linarith), ite_eq_left (by linarith),
          ite_eq_right hgt1.not_ge, ite_eq_left hlt2.le]
      · have heq : Real.pi - 2 * Real.pi / 3 = Real.pi / 3 := by ring
        rw [heq, ite_eq_left le_rfl, ite_eq_right (by linarith [Real.pi_pos]), ite_eq_left le_rfl]
        have hcos3 : Real.cos ((3 : ℝ) * (Real.pi / 3)) = -1 := by
          rw [show (3 : ℝ) * (Real.pi / 3) = Real.pi by ring, Real.cos_pi]
        rw [hcos3]; norm_num
      · rw [ite_eq_left (by linarith), ite_eq_right hgt1.not_ge,
          ite_eq_right hgt2.not_ge, hcos]
        ring
  have hres := hpi_sub (Real.pi / 2 - θ)
  rwa [show Real.pi - (Real.pi / 2 - θ) = Real.pi / 2 + θ by ring] at hres

end Papers.arxiv_2201_09272.Oscillator

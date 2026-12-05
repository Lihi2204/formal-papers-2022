module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad A. Khasawneh, Mohammed F. Daqaq,
   "Response Behavior of Bi-stable Point Wave Energy Absorbers under Harmonic Wave Excitations",
   arXiv:2202.00351, https://arxiv.org/abs/2202.00351. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Radiation Convolution Integral, Steady-State Voltage, and Averaged Power

This module formalizes the exact analytical integrations and steady-state identities from
Section 3 of Khasawneh and Daqaq, *Response Behavior of Bi-stable Point Wave Energy Absorbers
under Harmonic Wave Excitations* (`arXiv:2202.00351`).

## Main declarations

- `radKernel`, `radXi`, `radXiBar`, `radTransient`: third-order state-space radiation impulse
  response kernel, exact steady-state Fourier-Laplace convolution coefficients, and exponentially
  decaying initial-time boundary transient.
- `integral_radKernel_mul_exp`, `norm_radTransient_le`, `tendsto_radTransient`,
  `integral_radKernel_mul_deriv_harmonic`: exact evaluation of the radiation convolution integral
  against complex and real harmonic velocities, together with exponential decay of the transient
  term as `T₀ → ∞` for `0 < μ`.
- `radXiBar_table1_one_pos`, `radXiBar_table1_wn_pos`, `radXiBar_table1_wo_pos`,
  `radXiBar_era_one_pos`, `radXiBar_era_wn_pos`, `radXiBar_era_wo_pos`: positivity of the
  radiation damping coefficient `radXiBar` for both the rounded Table 1 parameters and the exact
  Eigensystem Realization Algorithm (ERA) parameters at representative frequencies.
- `steadyVoltage`, `hasDerivAt_steadyVoltage`, `hasDerivAt_steadyVoltage_deriv`: exact
  steady-state solution of the linear harvesting-circuit voltage differential equation.
- `periodAvg_sin_sq`, `periodAvg_sin_mul_sin_eq_zero`: period-average trigonometric orthogonality
  over `[0, 2 * π / Ω]` for positive integer harmonics.
- `avgPower`, `intraWellResponse`, `oddHarmonicResponse`, `interWellResponse`,
  `avgPower_intraWellResponse`, `avgPower_oddHarmonicResponse`, `avgPower_interWellResponse`:
  exact period-averaged absorbed power identities for intra-well and inter-well steady-state
  responses.
- `captureWidthRatio`, `captureWidthRatio_nonneg`, `captureWidthRatio_mono_avgPower`:
  capture width ratio (`CWR`) definition, nonnegativity, and monotonicity in averaged power.

## Source correspondence

- `\label{eq:h(t) analytical}` and `\label{eq:h(T0-tau)}`: `radKernel` and `radKernel_sub`.
- `\label{eq:convolution solution -intrawell}` and `\label{eq:C_1 -intrawell}`:
  `radXi`, `radXiBar`, `radTransient`, `integral_radKernel_mul_exp`, and
  `integral_radKernel_mul_deriv_harmonic`.
- `\label{eq:Intra-Subeq2}` and `\label{eq:Inter-Subeq1}`(b): `steadyVoltage` and
  `hasDerivAt_steadyVoltage`.
- `\label{eq: Normalized averaged power}`, `\label{eq: POWER intrawell}`, and
  `\label{eq: POWER interwell}`: `avgPower`, `avgPower_intraWellResponse`,
  `avgPower_oddHarmonicResponse`, and `avgPower_interWellResponse`.
- `\label{eq: CWR}`: `captureWidthRatio`.
-/

@[expose] public section

namespace Papers.arxiv_2202_00351

/-! ### Radiation kernel and exact Fourier-Laplace convolution -/

/-- Normalized third-order state-space radiation impulse response kernel
`h̄(u) = exp (-μ u) (λ₁ + λ₂ cos (μ u) + λ₃ sin (μ u))`. -/
noncomputable def radKernel (μ lam₁ lam₂ lam₃ u : ℝ) : ℝ :=
  Real.exp (-μ * u) * (lam₁ + lam₂ * Real.cos (μ * u) + lam₃ * Real.sin (μ * u))

/-- Definitional unfolding of `radKernel`. -/
theorem radKernel_def (μ lam₁ lam₂ lam₃ u : ℝ) :
    radKernel μ lam₁ lam₂ lam₃ u =
      Real.exp (-μ * u) * (lam₁ + lam₂ * Real.cos (μ * u) + lam₃ * Real.sin (μ * u)) :=
  rfl

/-- Evaluation of `radKernel` at `u`. -/
@[simp, grind =]
theorem radKernel_apply (μ lam₁ lam₂ lam₃ u : ℝ) :
    radKernel μ lam₁ lam₂ lam₃ u =
      Real.exp (-(μ * u)) * (lam₁ + lam₂ * Real.cos (μ * u) + lam₃ * Real.sin (μ * u)) := by
  simp [radKernel_def]

/-- Shifted kernel expansion `h̄(T₀ - τ)` in terms of `exp (-μ T₀)` and `exp (μ τ)`. -/
theorem radKernel_sub (μ lam₁ lam₂ lam₃ T₀ τ : ℝ) :
    radKernel μ lam₁ lam₂ lam₃ (T₀ - τ) =
      Real.exp (-μ * T₀) *
        (lam₁ * Real.exp (μ * τ) + lam₂ * Real.exp (μ * τ) * Real.cos (μ * τ - μ * T₀) -
          lam₃ * Real.exp (μ * τ) * Real.sin (μ * τ - μ * T₀)) := by
  rw [radKernel_def]
  have hexp : Real.exp (-μ * (T₀ - τ)) = Real.exp (-μ * T₀) * Real.exp (μ * τ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have harg : μ * τ - μ * T₀ = -(μ * (T₀ - τ)) := by ring
  rw [hexp, harg, Real.cos_neg, Real.sin_neg]
  ring

/-- In-phase radiation convolution coefficient `ξ(ω)` (radiation added-mass contribution). -/
noncomputable def radXi (μ lam₁ lam₂ lam₃ ω : ℝ) : ℝ :=
  lam₁ * ω / (μ ^ 2 + ω ^ 2) + (lam₂ * ω ^ 3 + 2 * lam₃ * μ ^ 2 * ω) / (4 * μ ^ 4 + ω ^ 4)

/-- Definitional unfolding of `radXi`. -/
theorem radXi_def (μ lam₁ lam₂ lam₃ ω : ℝ) :
    radXi μ lam₁ lam₂ lam₃ ω =
      lam₁ * ω / (μ ^ 2 + ω ^ 2) + (lam₂ * ω ^ 3 + 2 * lam₃ * μ ^ 2 * ω) / (4 * μ ^ 4 + ω ^ 4) :=
  rfl

/-- Evaluation of `radXi`. -/
@[simp, grind =]
theorem radXi_apply (μ lam₁ lam₂ lam₃ ω : ℝ) :
    radXi μ lam₁ lam₂ lam₃ ω =
      lam₁ * ω / (μ ^ 2 + ω ^ 2) + (lam₂ * ω ^ 3 + 2 * lam₃ * μ ^ 2 * ω) / (4 * μ ^ 4 + ω ^ 4) :=
  rfl

/-- Quadrature radiation convolution coefficient `ξ̄(ω)` (radiation damping contribution). -/
noncomputable def radXiBar (μ lam₁ lam₂ lam₃ ω : ℝ) : ℝ :=
  lam₁ * μ / (μ ^ 2 + ω ^ 2) +
    (lam₂ * (2 * μ ^ 3 + μ * ω ^ 2) + lam₃ * (2 * μ ^ 3 - μ * ω ^ 2)) / (4 * μ ^ 4 + ω ^ 4)

/-- Definitional unfolding of `radXiBar`. -/
theorem radXiBar_def (μ lam₁ lam₂ lam₃ ω : ℝ) :
    radXiBar μ lam₁ lam₂ lam₃ ω =
      lam₁ * μ / (μ ^ 2 + ω ^ 2) +
        (lam₂ * (2 * μ ^ 3 + μ * ω ^ 2) + lam₃ * (2 * μ ^ 3 - μ * ω ^ 2)) / (4 * μ ^ 4 + ω ^ 4) :=
  rfl

/-- Evaluation of `radXiBar`. -/
@[simp, grind =]
theorem radXiBar_apply (μ lam₁ lam₂ lam₃ ω : ℝ) :
    radXiBar μ lam₁ lam₂ lam₃ ω =
      lam₁ * μ / (μ ^ 2 + ω ^ 2) +
        (lam₂ * (2 * μ ^ 3 + μ * ω ^ 2) + lam₃ * (2 * μ ^ 3 - μ * ω ^ 2)) / (4 * μ ^ 4 + ω ^ 4) :=
  rfl

/-- Exact `τ = 0` boundary transient arising from integrating `h̄(T₀ - τ) (i ω e^{i ω τ})` over
`[0, T₀]`. -/
noncomputable def radTransient (μ lam₁ lam₂ lam₃ ω T₀ : ℝ) : ℂ :=
  -(Complex.I * (ω : ℂ) * Complex.exp (-(μ : ℂ) * (T₀ : ℂ)) *
    ((lam₁ : ℂ) / ((μ : ℂ) + Complex.I * (ω : ℂ)) +
      ((lam₂ : ℂ) - Complex.I * (lam₃ : ℂ)) * Complex.exp (Complex.I * (μ : ℂ) * (T₀ : ℂ)) /
        (2 * ((μ : ℂ) + Complex.I * ((ω : ℂ) - (μ : ℂ)))) +
      ((lam₂ : ℂ) + Complex.I * (lam₃ : ℂ)) * Complex.exp (-Complex.I * (μ : ℂ) * (T₀ : ℂ)) /
        (2 * ((μ : ℂ) + Complex.I * ((ω : ℂ) + (μ : ℂ))))))

/-- Definitional unfolding of `radTransient`. -/
theorem radTransient_def (μ lam₁ lam₂ lam₃ ω T₀ : ℝ) :
    radTransient μ lam₁ lam₂ lam₃ ω T₀ =
      -(Complex.I * (ω : ℂ) * Complex.exp (-(μ : ℂ) * (T₀ : ℂ)) *
        ((lam₁ : ℂ) / ((μ : ℂ) + Complex.I * (ω : ℂ)) +
          ((lam₂ : ℂ) - Complex.I * (lam₃ : ℂ)) * Complex.exp (Complex.I * (μ : ℂ) * (T₀ : ℂ)) /
            (2 * ((μ : ℂ) + Complex.I * ((ω : ℂ) - (μ : ℂ)))) +
          ((lam₂ : ℂ) + Complex.I * (lam₃ : ℂ)) * Complex.exp (-Complex.I * (μ : ℂ) * (T₀ : ℂ)) /
            (2 * ((μ : ℂ) + Complex.I * ((ω : ℂ) + (μ : ℂ)))))) :=
  rfl

/-- Evaluation of `radTransient`. -/
@[simp, grind =]
theorem radTransient_apply (μ lam₁ lam₂ lam₃ ω T₀ : ℝ) :
    radTransient μ lam₁ lam₂ lam₃ ω T₀ =
      -(Complex.I * (ω : ℂ) * Complex.exp (-((μ : ℂ) * (T₀ : ℂ))) *
        ((lam₁ : ℂ) / ((μ : ℂ) + Complex.I * (ω : ℂ)) +
          ((lam₂ : ℂ) - Complex.I * (lam₃ : ℂ)) * Complex.exp (Complex.I * (μ : ℂ) * (T₀ : ℂ)) /
            (2 * ((μ : ℂ) + Complex.I * ((ω : ℂ) - (μ : ℂ)))) +
          ((lam₂ : ℂ) + Complex.I * (lam₃ : ℂ)) *
            Complex.exp (-(Complex.I * (μ : ℂ) * (T₀ : ℂ))) /
            (2 * ((μ : ℂ) + Complex.I * ((ω : ℂ) + (μ : ℂ)))))) := by
  simp [radTransient_def, neg_mul]

private lemma radKernel_mul_exp_eq (μ lam₁ lam₂ lam₃ ω T₀ τ : ℝ) :
    (radKernel μ lam₁ lam₂ lam₃ (T₀ - τ) : ℂ) *
        (Complex.I * (ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ))) =
      Complex.I * (ω : ℂ) * (lam₁ : ℂ) * Complex.exp (-(μ : ℂ) * (T₀ : ℂ)) *
        Complex.exp (((μ : ℂ) + Complex.I * (ω : ℂ)) * (τ : ℂ)) +
      Complex.I * (ω : ℂ) * (((lam₂ : ℂ) - Complex.I * (lam₃ : ℂ)) / 2) *
        Complex.exp ((-(μ : ℂ) + Complex.I * (μ : ℂ)) * (T₀ : ℂ)) *
        Complex.exp (((μ : ℂ) + Complex.I * ((ω : ℂ) - (μ : ℂ))) * (τ : ℂ)) +
      Complex.I * (ω : ℂ) * (((lam₂ : ℂ) + Complex.I * (lam₃ : ℂ)) / 2) *
        Complex.exp ((-(μ : ℂ) - Complex.I * (μ : ℂ)) * (T₀ : ℂ)) *
        Complex.exp (((μ : ℂ) + Complex.I * ((ω : ℂ) + (μ : ℂ))) * (τ : ℂ)) := by
  set u : ℝ := T₀ - τ
  have hE₀ :
      Complex.exp (-(μ : ℂ) * (T₀ : ℂ)) *
          Complex.exp (((μ : ℂ) + Complex.I * (ω : ℂ)) * (τ : ℂ)) =
        Complex.exp (-(μ : ℂ) * (u : ℂ)) * Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast [u]
    ring
  have hE_pos :
      Complex.exp ((-(μ : ℂ) + Complex.I * (μ : ℂ)) * (T₀ : ℂ)) *
          Complex.exp (((μ : ℂ) + Complex.I * ((ω : ℂ) - (μ : ℂ))) * (τ : ℂ)) =
        Complex.exp (-(μ : ℂ) * (u : ℂ)) * Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) *
          Complex.exp (((μ * u : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast [u]
    ring
  have hE_neg :
      Complex.exp ((-(μ : ℂ) - Complex.I * (μ : ℂ)) * (T₀ : ℂ)) *
          Complex.exp (((μ : ℂ) + Complex.I * ((ω : ℂ) + (μ : ℂ))) * (τ : ℂ)) =
        Complex.exp (-(μ : ℂ) * (u : ℂ)) * Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) *
          Complex.exp (((-(μ * u) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast [u]
    ring
  have hcos :
      ((Real.cos (μ * u) : ℝ) : ℂ) =
        (Complex.exp (((μ * u : ℝ) : ℂ) * Complex.I) +
          Complex.exp (((-(μ * u) : ℝ) : ℂ) * Complex.I)) / 2 := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
      Complex.sin_neg, Complex.ofReal_cos]
    ring
  have hsin :
      ((Real.sin (μ * u) : ℝ) : ℂ) =
        -Complex.I * (Complex.exp (((μ * u : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((-(μ * u) : ℝ) : ℂ) * Complex.I)) / 2 := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
      Complex.sin_neg, Complex.ofReal_sin]
    linear_combination Complex.sin ↑(μ * u) * Complex.I_sq
  have hker :
      (radKernel μ lam₁ lam₂ lam₃ u : ℂ) =
        Complex.exp (-(μ : ℂ) * (u : ℂ)) *
          ((lam₁ : ℂ) + (lam₂ : ℂ) * (Real.cos (μ * u) : ℂ) +
            (lam₃ : ℂ) * (Real.sin (μ * u) : ℂ)) := by
    rw [radKernel_def]
    push_cast
    rfl
  calc
    (radKernel μ lam₁ lam₂ lam₃ (T₀ - τ) : ℂ) *
        (Complex.I * (ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)))
      = Complex.exp (-(μ : ℂ) * (u : ℂ)) * Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) *
          (Complex.I * (ω : ℂ)) *
          ((lam₁ : ℂ) + (lam₂ : ℂ) * (Real.cos (μ * u) : ℂ) +
            (lam₃ : ℂ) * (Real.sin (μ * u) : ℂ)) := by
          rw [hker]
          ring
    _ = Complex.I * (ω : ℂ) * (lam₁ : ℂ) *
          (Complex.exp (-(μ : ℂ) * (T₀ : ℂ)) *
            Complex.exp (((μ : ℂ) + Complex.I * (ω : ℂ)) * (τ : ℂ))) +
        Complex.I * (ω : ℂ) * (((lam₂ : ℂ) - Complex.I * (lam₃ : ℂ)) / 2) *
          (Complex.exp ((-(μ : ℂ) + Complex.I * (μ : ℂ)) * (T₀ : ℂ)) *
            Complex.exp (((μ : ℂ) + Complex.I * ((ω : ℂ) - (μ : ℂ))) * (τ : ℂ))) +
        Complex.I * (ω : ℂ) * (((lam₂ : ℂ) + Complex.I * (lam₃ : ℂ)) / 2) *
          (Complex.exp ((-(μ : ℂ) - Complex.I * (μ : ℂ)) * (T₀ : ℂ)) *
            Complex.exp (((μ : ℂ) + Complex.I * ((ω : ℂ) + (μ : ℂ))) * (τ : ℂ))) := by
          rw [hE₀, hE_pos, hE_neg, hcos, hsin]
          ring
    _ = _ := by ring

private lemma re_add_I_mul_ne_zero {μ : ℝ} (hμ : 0 < μ) (y : ℝ) :
    (μ : ℂ) + Complex.I * (y : ℂ) ≠ 0 := by
  intro h
  have hre := congr_arg Complex.re h
  simp at hre
  linarith

private lemma radXi_add_I_radXiBar_eq {μ : ℝ} (hμ : 0 < μ) (lam₁ lam₂ lam₃ ω : ℝ) :
    Complex.I * (ω : ℂ) *
      ((lam₁ : ℂ) / ((μ : ℂ) + Complex.I * (ω : ℂ)) +
        ((lam₂ : ℂ) - Complex.I * (lam₃ : ℂ)) /
          (2 * ((μ : ℂ) + Complex.I * ((ω : ℂ) - (μ : ℂ)))) +
        ((lam₂ : ℂ) + Complex.I * (lam₃ : ℂ)) /
          (2 * ((μ : ℂ) + Complex.I * ((ω : ℂ) + (μ : ℂ))))) =
      (ω : ℂ) *
        ((radXi μ lam₁ lam₂ lam₃ ω : ℂ) + Complex.I * (radXiBar μ lam₁ lam₂ lam₃ ω : ℂ)) := by
  have hc₀ : (μ : ℂ) + Complex.I * (ω : ℂ) ≠ 0 := re_add_I_mul_ne_zero hμ ω
  have hc_pos : (μ : ℂ) + Complex.I * ((ω : ℂ) - (μ : ℂ)) ≠ 0 := by
    simpa [Complex.ofReal_sub] using re_add_I_mul_ne_zero hμ (ω - μ)
  have hc_neg : (μ : ℂ) + Complex.I * ((ω : ℂ) + (μ : ℂ)) ≠ 0 := by
    simpa [Complex.ofReal_add] using re_add_I_mul_ne_zero hμ (ω + μ)
  have hd₁ : μ ^ 2 + ω ^ 2 ≠ 0 := by positivity
  have hd₂ : 4 * μ ^ 4 + ω ^ 4 ≠ 0 := by positivity
  have h1 :
      Complex.I * (ω : ℂ) * ((lam₁ : ℂ) / ((μ : ℂ) + Complex.I * (ω : ℂ))) =
        (ω : ℂ) * (((lam₁ * ω / (μ ^ 2 + ω ^ 2) : ℝ) : ℂ) +
          Complex.I * ((lam₁ * μ / (μ ^ 2 + ω ^ 2) : ℝ) : ℂ)) := by
    have hrhs :
        (ω : ℂ) * (((lam₁ * ω / (μ ^ 2 + ω ^ 2) : ℝ) : ℂ) +
            Complex.I * ((lam₁ * μ / (μ ^ 2 + ω ^ 2) : ℝ) : ℂ)) =
          ((ω : ℂ) * ((lam₁ * ω : ℝ) : ℂ) +
            Complex.I * (ω : ℂ) * ((lam₁ * μ : ℝ) : ℂ)) / ((μ ^ 2 + ω ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [mul_div_assoc', hrhs, div_eq_div_iff hc₀ (Complex.ofReal_ne_zero.mpr hd₁)]
    apply Complex.ext <;> simp [-Complex.ofReal_pow] <;> ring
  have h2 :
      Complex.I * (ω : ℂ) *
          (((lam₂ : ℂ) - Complex.I * (lam₃ : ℂ)) /
            (2 * ((μ : ℂ) + Complex.I * ((ω : ℂ) - (μ : ℂ)))) +
          ((lam₂ : ℂ) + Complex.I * (lam₃ : ℂ)) /
            (2 * ((μ : ℂ) + Complex.I * ((ω : ℂ) + (μ : ℂ))))) =
        (ω : ℂ) *
          ((((lam₂ * ω ^ 3 + 2 * lam₃ * μ ^ 2 * ω) / (4 * μ ^ 4 + ω ^ 4) : ℝ) : ℂ) +
            Complex.I * (((lam₂ * (2 * μ ^ 3 + μ * ω ^ 2) +
              lam₃ * (2 * μ ^ 3 - μ * ω ^ 2)) / (4 * μ ^ 4 + ω ^ 4) : ℝ) : ℂ)) := by
    have hcomb :
        ((lam₂ : ℂ) - Complex.I * (lam₃ : ℂ)) /
            (2 * ((μ : ℂ) + Complex.I * ((ω : ℂ) - (μ : ℂ)))) +
          ((lam₂ : ℂ) + Complex.I * (lam₃ : ℂ)) /
            (2 * ((μ : ℂ) + Complex.I * ((ω : ℂ) + (μ : ℂ)))) =
          (((lam₂ : ℂ) - Complex.I * (lam₃ : ℂ)) *
              ((μ : ℂ) + Complex.I * ((ω : ℂ) + (μ : ℂ))) +
            ((lam₂ : ℂ) + Complex.I * (lam₃ : ℂ)) *
              ((μ : ℂ) + Complex.I * ((ω : ℂ) - (μ : ℂ)))) /
            (2 * (((μ : ℂ) + Complex.I * ((ω : ℂ) - (μ : ℂ))) *
              ((μ : ℂ) + Complex.I * ((ω : ℂ) + (μ : ℂ))))) := by
      field_simp
    have hden : 2 * (((μ : ℂ) + Complex.I * ((ω : ℂ) - (μ : ℂ))) *
        ((μ : ℂ) + Complex.I * ((ω : ℂ) + (μ : ℂ)))) ≠ 0 :=
      mul_ne_zero two_ne_zero (mul_ne_zero hc_pos hc_neg)
    have hrhs :
        (ω : ℂ) *
            ((((lam₂ * ω ^ 3 + 2 * lam₃ * μ ^ 2 * ω) / (4 * μ ^ 4 + ω ^ 4) : ℝ) : ℂ) +
              Complex.I * (((lam₂ * (2 * μ ^ 3 + μ * ω ^ 2) +
                lam₃ * (2 * μ ^ 3 - μ * ω ^ 2)) / (4 * μ ^ 4 + ω ^ 4) : ℝ) : ℂ)) =
          (ω : ℂ) * (((lam₂ * ω ^ 3 + 2 * lam₃ * μ ^ 2 * ω : ℝ) : ℂ) +
              Complex.I * ((lam₂ * (2 * μ ^ 3 + μ * ω ^ 2) +
                lam₃ * (2 * μ ^ 3 - μ * ω ^ 2) : ℝ) : ℂ)) /
            ((4 * μ ^ 4 + ω ^ 4 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcomb, mul_div_assoc', hrhs, div_eq_div_iff hden (Complex.ofReal_ne_zero.mpr hd₂)]
    apply Complex.ext <;> simp [-Complex.ofReal_pow] <;> ring
  rw [radXi_def, radXiBar_def]
  push_cast
  calc
    Complex.I * (ω : ℂ) *
        ((lam₁ : ℂ) / ((μ : ℂ) + Complex.I * (ω : ℂ)) +
          ((lam₂ : ℂ) - Complex.I * (lam₃ : ℂ)) /
            (2 * ((μ : ℂ) + Complex.I * ((ω : ℂ) - (μ : ℂ)))) +
          ((lam₂ : ℂ) + Complex.I * (lam₃ : ℂ)) /
            (2 * ((μ : ℂ) + Complex.I * ((ω : ℂ) + (μ : ℂ)))))
      = Complex.I * (ω : ℂ) * ((lam₁ : ℂ) / ((μ : ℂ) + Complex.I * (ω : ℂ))) +
          Complex.I * (ω : ℂ) *
            (((lam₂ : ℂ) - Complex.I * (lam₃ : ℂ)) /
              (2 * ((μ : ℂ) + Complex.I * ((ω : ℂ) - (μ : ℂ)))) +
            ((lam₂ : ℂ) + Complex.I * (lam₃ : ℂ)) /
              (2 * ((μ : ℂ) + Complex.I * ((ω : ℂ) + (μ : ℂ))))) := by ring
    _ = _ := by rw [h1, h2]; push_cast; ring

/-- Exact Fourier-Laplace radiation convolution integral over `[0, T₀]` for `0 < μ`. -/
theorem integral_radKernel_mul_exp {μ : ℝ} (hμ : 0 < μ) (lam₁ lam₂ lam₃ ω T₀ : ℝ) :
    (∫ τ in (0 : ℝ)..T₀,
      (radKernel μ lam₁ lam₂ lam₃ (T₀ - τ) : ℂ) *
        (Complex.I * (ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)))) =
      (ω : ℂ) * ((radXi μ lam₁ lam₂ lam₃ ω : ℂ) + Complex.I * (radXiBar μ lam₁ lam₂ lam₃ ω : ℂ)) *
        Complex.exp (Complex.I * (ω : ℂ) * (T₀ : ℂ)) +
      radTransient μ lam₁ lam₂ lam₃ ω T₀ := by
  have hc₀ : (μ : ℂ) + Complex.I * (ω : ℂ) ≠ 0 := re_add_I_mul_ne_zero hμ ω
  have hc_pos : (μ : ℂ) + Complex.I * ((ω : ℂ) - (μ : ℂ)) ≠ 0 := by
    simpa [Complex.ofReal_sub] using re_add_I_mul_ne_zero hμ (ω - μ)
  have hc_neg : (μ : ℂ) + Complex.I * ((ω : ℂ) + (μ : ℂ)) ≠ 0 := by
    simpa [Complex.ofReal_add] using re_add_I_mul_ne_zero hμ (ω + μ)
  let c₀ : ℂ := (μ : ℂ) + Complex.I * (ω : ℂ)
  let c_pos : ℂ := (μ : ℂ) + Complex.I * ((ω : ℂ) - (μ : ℂ))
  let c_neg : ℂ := (μ : ℂ) + Complex.I * ((ω : ℂ) + (μ : ℂ))
  let k₀ : ℂ := Complex.I * (ω : ℂ) * (lam₁ : ℂ) * Complex.exp (-(μ : ℂ) * (T₀ : ℂ))
  let k_pos : ℂ := Complex.I * (ω : ℂ) * (((lam₂ : ℂ) - Complex.I * (lam₃ : ℂ)) / 2) *
    Complex.exp ((-(μ : ℂ) + Complex.I * (μ : ℂ)) * (T₀ : ℂ))
  let k_neg : ℂ := Complex.I * (ω : ℂ) * (((lam₂ : ℂ) + Complex.I * (lam₃ : ℂ)) / 2) *
    Complex.exp ((-(μ : ℂ) - Complex.I * (μ : ℂ)) * (T₀ : ℂ))
  have hi₀ : IntervalIntegrable (fun τ : ℝ ↦ k₀ * Complex.exp (c₀ * (τ : ℂ)))
      MeasureTheory.volume 0 T₀ :=
    (Continuous.intervalIntegrable (by fun_prop) 0 T₀)
  have hi_pos : IntervalIntegrable (fun τ : ℝ ↦ k_pos * Complex.exp (c_pos * (τ : ℂ)))
      MeasureTheory.volume 0 T₀ :=
    (Continuous.intervalIntegrable (by fun_prop) 0 T₀)
  have hi_neg : IntervalIntegrable (fun τ : ℝ ↦ k_neg * Complex.exp (c_neg * (τ : ℂ)))
      MeasureTheory.volume 0 T₀ :=
    (Continuous.intervalIntegrable (by fun_prop) 0 T₀)
  have hsplit :
      (∫ τ in (0 : ℝ)..T₀,
        (radKernel μ lam₁ lam₂ lam₃ (T₀ - τ) : ℂ) *
          (Complex.I * (ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)))) =
      k₀ * ((Complex.exp (c₀ * (T₀ : ℂ)) - 1) / c₀) +
        k_pos * ((Complex.exp (c_pos * (T₀ : ℂ)) - 1) / c_pos) +
        k_neg * ((Complex.exp (c_neg * (T₀ : ℂ)) - 1) / c_neg) := by
    simp_rw [radKernel_mul_exp_eq μ lam₁ lam₂ lam₃ ω T₀]
    rw [intervalIntegral.integral_add (hi₀.add hi_pos) hi_neg,
      intervalIntegral.integral_add hi₀ hi_pos,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      integral_exp_mul_complex hc₀, integral_exp_mul_complex hc_pos,
      integral_exp_mul_complex hc_neg]
    simp [c₀, c_pos, c_neg, k₀, k_pos, k_neg]
  have hp₀ :
      Complex.exp (-(μ : ℂ) * (T₀ : ℂ)) * Complex.exp (c₀ * (T₀ : ℂ)) =
        Complex.exp (Complex.I * (ω : ℂ) * (T₀ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; simp [c₀]; ring
  have hp_pos :
      Complex.exp ((-(μ : ℂ) + Complex.I * (μ : ℂ)) * (T₀ : ℂ)) *
          Complex.exp (c_pos * (T₀ : ℂ)) =
        Complex.exp (Complex.I * (ω : ℂ) * (T₀ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; simp [c_pos]; ring
  have hp_neg :
      Complex.exp ((-(μ : ℂ) - Complex.I * (μ : ℂ)) * (T₀ : ℂ)) *
          Complex.exp (c_neg * (T₀ : ℂ)) =
        Complex.exp (Complex.I * (ω : ℂ) * (T₀ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; simp [c_neg]; ring
  have hq_pos :
      Complex.exp ((-(μ : ℂ) + Complex.I * (μ : ℂ)) * (T₀ : ℂ)) =
        Complex.exp (-(μ : ℂ) * (T₀ : ℂ)) * Complex.exp (Complex.I * (μ : ℂ) * (T₀ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hq_neg :
      Complex.exp ((-(μ : ℂ) - Complex.I * (μ : ℂ)) * (T₀ : ℂ)) =
        Complex.exp (-(μ : ℂ) * (T₀ : ℂ)) * Complex.exp (-Complex.I * (μ : ℂ) * (T₀ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hsplit]
  have hrearr :
      k₀ * ((Complex.exp (c₀ * (T₀ : ℂ)) - 1) / c₀) +
        k_pos * ((Complex.exp (c_pos * (T₀ : ℂ)) - 1) / c_pos) +
        k_neg * ((Complex.exp (c_neg * (T₀ : ℂ)) - 1) / c_neg) =
      (Complex.I * (ω : ℂ) *
        ((lam₁ : ℂ) / c₀ + ((lam₂ : ℂ) - Complex.I * (lam₃ : ℂ)) / (2 * c_pos) +
          ((lam₂ : ℂ) + Complex.I * (lam₃ : ℂ)) / (2 * c_neg))) *
        Complex.exp (Complex.I * (ω : ℂ) * (T₀ : ℂ)) +
      radTransient μ lam₁ lam₂ lam₃ ω T₀ := by
    simp only [k₀, k_pos, k_neg]
    have ht₀ :
        Complex.I * (ω : ℂ) * (lam₁ : ℂ) * Complex.exp (-(μ : ℂ) * (T₀ : ℂ)) *
          ((Complex.exp (c₀ * (T₀ : ℂ)) - 1) / c₀) =
        Complex.I * (ω : ℂ) * ((lam₁ : ℂ) / c₀) * Complex.exp (Complex.I * (ω : ℂ) * (T₀ : ℂ)) -
          Complex.I * (ω : ℂ) * Complex.exp (-(μ : ℂ) * (T₀ : ℂ)) * ((lam₁ : ℂ) / c₀) := by
      calc
        Complex.I * (ω : ℂ) * (lam₁ : ℂ) * Complex.exp (-(μ : ℂ) * (T₀ : ℂ)) *
            ((Complex.exp (c₀ * (T₀ : ℂ)) - 1) / c₀)
          = Complex.I * (ω : ℂ) * (lam₁ : ℂ) *
              (Complex.exp (-(μ : ℂ) * (T₀ : ℂ)) * Complex.exp (c₀ * (T₀ : ℂ)) -
                Complex.exp (-(μ : ℂ) * (T₀ : ℂ))) / c₀ := by ring
        _ = Complex.I * (ω : ℂ) * (lam₁ : ℂ) *
              (Complex.exp (Complex.I * (ω : ℂ) * (T₀ : ℂ)) -
                Complex.exp (-(μ : ℂ) * (T₀ : ℂ))) / c₀ := by rw [hp₀]
        _ = _ := by ring
    have ht_pos :
        Complex.I * (ω : ℂ) * (((lam₂ : ℂ) - Complex.I * (lam₃ : ℂ)) / 2) *
          Complex.exp ((-(μ : ℂ) + Complex.I * (μ : ℂ)) * (T₀ : ℂ)) *
          ((Complex.exp (c_pos * (T₀ : ℂ)) - 1) / c_pos) =
        Complex.I * (ω : ℂ) * (((lam₂ : ℂ) - Complex.I * (lam₃ : ℂ)) / (2 * c_pos)) *
          Complex.exp (Complex.I * (ω : ℂ) * (T₀ : ℂ)) -
          Complex.I * (ω : ℂ) * Complex.exp (-(μ : ℂ) * (T₀ : ℂ)) *
            (((lam₂ : ℂ) - Complex.I * (lam₃ : ℂ)) *
              Complex.exp (Complex.I * (μ : ℂ) * (T₀ : ℂ)) / (2 * c_pos)) := by
      calc
        Complex.I * (ω : ℂ) * (((lam₂ : ℂ) - Complex.I * (lam₃ : ℂ)) / 2) *
            Complex.exp ((-(μ : ℂ) + Complex.I * (μ : ℂ)) * (T₀ : ℂ)) *
            ((Complex.exp (c_pos * (T₀ : ℂ)) - 1) / c_pos)
          = Complex.I * (ω : ℂ) * ((lam₂ : ℂ) - Complex.I * (lam₃ : ℂ)) *
              (Complex.exp ((-(μ : ℂ) + Complex.I * (μ : ℂ)) * (T₀ : ℂ)) *
                Complex.exp (c_pos * (T₀ : ℂ)) -
                Complex.exp ((-(μ : ℂ) + Complex.I * (μ : ℂ)) * (T₀ : ℂ))) / (2 * c_pos) := by
              field_simp [hc_pos]
        _ = Complex.I * (ω : ℂ) * ((lam₂ : ℂ) - Complex.I * (lam₃ : ℂ)) *
              (Complex.exp (Complex.I * (ω : ℂ) * (T₀ : ℂ)) -
                Complex.exp (-(μ : ℂ) * (T₀ : ℂ)) *
                  Complex.exp (Complex.I * (μ : ℂ) * (T₀ : ℂ))) / (2 * c_pos) := by
              rw [hp_pos, hq_pos]
        _ = _ := by ring
    have ht_neg :
        Complex.I * (ω : ℂ) * (((lam₂ : ℂ) + Complex.I * (lam₃ : ℂ)) / 2) *
          Complex.exp ((-(μ : ℂ) - Complex.I * (μ : ℂ)) * (T₀ : ℂ)) *
          ((Complex.exp (c_neg * (T₀ : ℂ)) - 1) / c_neg) =
        Complex.I * (ω : ℂ) * (((lam₂ : ℂ) + Complex.I * (lam₃ : ℂ)) / (2 * c_neg)) *
          Complex.exp (Complex.I * (ω : ℂ) * (T₀ : ℂ)) -
          Complex.I * (ω : ℂ) * Complex.exp (-(μ : ℂ) * (T₀ : ℂ)) *
            (((lam₂ : ℂ) + Complex.I * (lam₃ : ℂ)) *
              Complex.exp (-Complex.I * (μ : ℂ) * (T₀ : ℂ)) / (2 * c_neg)) := by
      calc
        Complex.I * (ω : ℂ) * (((lam₂ : ℂ) + Complex.I * (lam₃ : ℂ)) / 2) *
            Complex.exp ((-(μ : ℂ) - Complex.I * (μ : ℂ)) * (T₀ : ℂ)) *
            ((Complex.exp (c_neg * (T₀ : ℂ)) - 1) / c_neg)
          = Complex.I * (ω : ℂ) * ((lam₂ : ℂ) + Complex.I * (lam₃ : ℂ)) *
              (Complex.exp ((-(μ : ℂ) - Complex.I * (μ : ℂ)) * (T₀ : ℂ)) *
                Complex.exp (c_neg * (T₀ : ℂ)) -
                Complex.exp ((-(μ : ℂ) - Complex.I * (μ : ℂ)) * (T₀ : ℂ))) / (2 * c_neg) := by
              field_simp [hc_neg]
        _ = Complex.I * (ω : ℂ) * ((lam₂ : ℂ) + Complex.I * (lam₃ : ℂ)) *
              (Complex.exp (Complex.I * (ω : ℂ) * (T₀ : ℂ)) -
                Complex.exp (-(μ : ℂ) * (T₀ : ℂ)) *
                  Complex.exp (-Complex.I * (μ : ℂ) * (T₀ : ℂ))) / (2 * c_neg) := by
              rw [hp_neg, hq_neg]
        _ = _ := by ring
    rw [ht₀, ht_pos, ht_neg, radTransient_def]
    dsimp only [c₀, c_pos, c_neg]
    ring
  rw [hrearr, radXi_add_I_radXiBar_eq hμ]

private lemma inv_norm_re_add_I_mul_le {μ : ℝ} (hμ : 0 < μ) (y : ℝ) :
    ‖(μ : ℂ) + Complex.I * (y : ℂ)‖⁻¹ ≤ μ⁻¹ := by
  have hre : μ ≤ ‖(μ : ℂ) + Complex.I * (y : ℂ)‖ := by
    calc
      μ = ((μ : ℂ) + Complex.I * (y : ℂ)).re := by simp
      _ ≤ |((μ : ℂ) + Complex.I * (y : ℂ)).re| := le_abs_self _
      _ ≤ ‖(μ : ℂ) + Complex.I * (y : ℂ)‖ := Complex.abs_re_le_norm _
  exact inv_anti₀ hμ hre

/-- Exponential decay bound on the boundary transient `radTransient` for `0 < μ`. -/
theorem norm_radTransient_le {μ : ℝ} (hμ : 0 < μ) (lam₁ lam₂ lam₃ ω T₀ : ℝ) :
    ‖radTransient μ lam₁ lam₂ lam₃ ω T₀‖ ≤
      (|ω| * (|lam₁| + |lam₂| + |lam₃|) / μ) * Real.exp (-μ * T₀) := by
  rw [radTransient_def, norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_I,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  have hexp_re : (-(μ : ℂ) * (T₀ : ℂ)).re = -μ * T₀ := by simp
  rw [hexp_re, one_mul]
  have h1 : ‖(lam₁ : ℂ) / ((μ : ℂ) + Complex.I * (ω : ℂ))‖ ≤ |lam₁| / μ := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_norm_re_add_I_mul_le hμ ω) (abs_nonneg _)
  have h2 :
      ‖((lam₂ : ℂ) - Complex.I * (lam₃ : ℂ)) * Complex.exp (Complex.I * (μ : ℂ) * (T₀ : ℂ)) /
          (2 * ((μ : ℂ) + Complex.I * ((ω : ℂ) - (μ : ℂ))))‖ ≤
        (|lam₂| + |lam₃|) / (2 * μ) := by
    rw [norm_div, norm_mul, Complex.norm_exp, norm_mul]
    have hre : (Complex.I * (μ : ℂ) * (T₀ : ℂ)).re = 0 := by simp
    have h2norm : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [hre, Real.exp_zero, mul_one, h2norm, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    have hsub : ‖(lam₂ : ℂ) - Complex.I * (lam₃ : ℂ)‖ ≤ |lam₂| + |lam₃| := by
      calc
        ‖(lam₂ : ℂ) - Complex.I * (lam₃ : ℂ)‖
          ≤ ‖(lam₂ : ℂ)‖ + ‖Complex.I * (lam₃ : ℂ)‖ := norm_sub_le _ _
        _ = |lam₂| + |lam₃| := by
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
    have hinv : ‖(μ : ℂ) + Complex.I * ((ω : ℂ) - (μ : ℂ))‖⁻¹ ≤ μ⁻¹ := by
      simpa [Complex.ofReal_sub] using inv_norm_re_add_I_mul_le hμ (ω - μ)
    calc
      ‖(lam₂ : ℂ) - Complex.I * (lam₃ : ℂ)‖ *
          (2⁻¹ * ‖(μ : ℂ) + Complex.I * ((ω : ℂ) - (μ : ℂ))‖⁻¹)
        ≤ (|lam₂| + |lam₃|) * (2⁻¹ * μ⁻¹) := by
          gcongr
      _ = (|lam₂| + |lam₃|) / (2 * μ) := by rw [div_eq_mul_inv, mul_inv]
  have h3 :
      ‖((lam₂ : ℂ) + Complex.I * (lam₃ : ℂ)) * Complex.exp (-Complex.I * (μ : ℂ) * (T₀ : ℂ)) /
          (2 * ((μ : ℂ) + Complex.I * ((ω : ℂ) + (μ : ℂ))))‖ ≤
        (|lam₂| + |lam₃|) / (2 * μ) := by
    rw [norm_div, norm_mul, Complex.norm_exp, norm_mul]
    have hre : (-Complex.I * (μ : ℂ) * (T₀ : ℂ)).re = 0 := by simp
    have h2norm : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [hre, Real.exp_zero, mul_one, h2norm, div_eq_mul_inv, mul_inv]
    have hadd : ‖(lam₂ : ℂ) + Complex.I * (lam₃ : ℂ)‖ ≤ |lam₂| + |lam₃| := by
      calc
        ‖(lam₂ : ℂ) + Complex.I * (lam₃ : ℂ)‖
          ≤ ‖(lam₂ : ℂ)‖ + ‖Complex.I * (lam₃ : ℂ)‖ := norm_add_le _ _
        _ = |lam₂| + |lam₃| := by
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
    have hinv : ‖(μ : ℂ) + Complex.I * ((ω : ℂ) + (μ : ℂ))‖⁻¹ ≤ μ⁻¹ := by
      simpa [Complex.ofReal_add] using inv_norm_re_add_I_mul_le hμ (ω + μ)
    calc
      ‖(lam₂ : ℂ) + Complex.I * (lam₃ : ℂ)‖ *
          (2⁻¹ * ‖(μ : ℂ) + Complex.I * ((ω : ℂ) + (μ : ℂ))‖⁻¹)
        ≤ (|lam₂| + |lam₃|) * (2⁻¹ * μ⁻¹) := by
          gcongr
      _ = (|lam₂| + |lam₃|) / (2 * μ) := by rw [div_eq_mul_inv, mul_inv]
  have hsum :
      ‖(lam₁ : ℂ) / ((μ : ℂ) + Complex.I * (ω : ℂ)) +
          ((lam₂ : ℂ) - Complex.I * (lam₃ : ℂ)) * Complex.exp (Complex.I * (μ : ℂ) * (T₀ : ℂ)) /
            (2 * ((μ : ℂ) + Complex.I * ((ω : ℂ) - (μ : ℂ)))) +
          ((lam₂ : ℂ) + Complex.I * (lam₃ : ℂ)) * Complex.exp (-Complex.I * (μ : ℂ) * (T₀ : ℂ)) /
            (2 * ((μ : ℂ) + Complex.I * ((ω : ℂ) + (μ : ℂ))))‖ ≤
        (|lam₁| + |lam₂| + |lam₃|) / μ := by
    calc
      ‖_ + _ + _‖ ≤ ‖_ + _‖ + ‖_‖ := norm_add_le _ _
      _ ≤ (‖_‖ + ‖_‖) + ‖_‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ |lam₁| / μ + (|lam₂| + |lam₃|) / (2 * μ) + (|lam₂| + |lam₃|) / (2 * μ) :=
          add_le_add (add_le_add h1 h2) h3
      _ = (|lam₁| + |lam₂| + |lam₃|) / μ := by ring
  calc
    |ω| * Real.exp (-μ * T₀) * ‖_ + _ + _‖
      ≤ |ω| * Real.exp (-μ * T₀) * ((|lam₁| + |lam₂| + |lam₃|) / μ) := by
        gcongr
    _ = (|ω| * (|lam₁| + |lam₂| + |lam₃|) / μ) * Real.exp (-μ * T₀) := by ring

/-- The boundary transient `radTransient μ lam₁ lam₂ lam₃ ω T₀` converges to `0` as `T₀ → ∞`
whenever `0 < μ`. -/
theorem tendsto_radTransient {μ : ℝ} (hμ : 0 < μ) (lam₁ lam₂ lam₃ ω : ℝ) :
    Filter.Tendsto (radTransient μ lam₁ lam₂ lam₃ ω) Filter.atTop (nhds 0) := by
  let C : ℝ := |ω| * (|lam₁| + |lam₂| + |lam₃|) / μ
  have hlim : Filter.Tendsto (fun T₀ : ℝ ↦ C * Real.exp (-μ * T₀)) Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto (fun T₀ : ℝ ↦ μ * T₀) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hμ Filter.tendsto_id
    have hexp : Filter.Tendsto (fun T₀ : ℝ ↦ Real.exp (-(μ * T₀))) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
    simpa [C, neg_mul] using hexp.const_mul C
  exact squeeze_zero_norm (fun T₀ ↦ norm_radTransient_le hμ lam₁ lam₂ lam₃ ω T₀) hlim

/-- Derivative of the real harmonic displacement `τ ↦ 2 Re(A exp (i ω τ))`. -/
theorem hasDerivAt_harmonicComplexRe (A : ℂ) (ω τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 2 * (A * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ))).re)
      (2 * (Complex.I * (ω : ℂ) * A * Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ))).re) τ := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * (ω : ℂ) * (s : ℂ)) (Complex.I * (ω : ℂ)) τ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := τ)).const_mul (Complex.I * (ω : ℂ))
  have h2 :
      HasDerivAt (fun s : ℝ ↦ A * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)))
        (Complex.I * (ω : ℂ) * A * Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ))) τ :=
    (((Complex.hasDerivAt_exp _).scomp τ h1).const_mul A).congr_deriv (by ring)
  have h3 :
      HasDerivAt (fun s : ℝ ↦ (A * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ))).re)
        (Complex.I * (ω : ℂ) * A * Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ))).re τ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ h2
  exact h3.const_mul 2

/-- `deriv` evaluation for `τ ↦ 2 Re(A exp (i ω τ))`. -/
theorem deriv_harmonicComplexRe (A : ℂ) (ω τ : ℝ) :
    deriv (fun s : ℝ ↦ 2 * (A * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ))).re) τ =
      2 * (Complex.I * (ω : ℂ) * A * Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ))).re :=
  (hasDerivAt_harmonicComplexRe A ω τ).deriv

/-- Real harmonic-velocity radiation convolution identity for `z₀(τ) = 2 Re(A exp (i ω τ))`. -/
theorem integral_radKernel_mul_deriv_harmonic {μ : ℝ} (hμ : 0 < μ) (lam₁ lam₂ lam₃ ω T₀ : ℝ)
    (A : ℂ) :
    (∫ τ in (0 : ℝ)..T₀,
      radKernel μ lam₁ lam₂ lam₃ (T₀ - τ) *
        deriv (fun s : ℝ ↦ 2 * (A * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ))).re) τ) =
      2 * ((ω : ℂ) *
        ((radXi μ lam₁ lam₂ lam₃ ω : ℂ) + Complex.I * (radXiBar μ lam₁ lam₂ lam₃ ω : ℂ)) *
        A * Complex.exp (Complex.I * (ω : ℂ) * (T₀ : ℂ))).re +
      2 * (A * radTransient μ lam₁ lam₂ lam₃ ω T₀).re := by
  let g : ℝ → ℂ := fun τ ↦
    (radKernel μ lam₁ lam₂ lam₃ (T₀ - τ) : ℂ) *
      (Complex.I * (ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)))
  have hpt :
      ∀ τ : ℝ,
        radKernel μ lam₁ lam₂ lam₃ (T₀ - τ) *
            deriv (fun s : ℝ ↦ 2 * (A * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ))).re) τ =
          2 * Complex.reCLM (A * g τ) := by
    intro τ
    rw [deriv_harmonicComplexRe]
    change radKernel μ lam₁ lam₂ lam₃ (T₀ - τ) *
        (2 * (Complex.I * (ω : ℂ) * A * Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ))).re) =
      2 * (A * ((radKernel μ lam₁ lam₂ lam₃ (T₀ - τ) : ℂ) *
        (Complex.I * (ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ))))).re
    have hmul :
        A * ((radKernel μ lam₁ lam₂ lam₃ (T₀ - τ) : ℂ) *
            (Complex.I * (ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)))) =
          (radKernel μ lam₁ lam₂ lam₃ (T₀ - τ) : ℂ) *
            (Complex.I * (ω : ℂ) * A * Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ))) := by ring
    rw [hmul, Complex.re_ofReal_mul]
    ring
  have hg_cont : Continuous g := by
    dsimp only [g, radKernel]
    fun_prop
  have hint : IntervalIntegrable (fun τ : ℝ ↦ A * g τ) MeasureTheory.volume 0 T₀ :=
    (Continuous.intervalIntegrable (continuous_const.mul hg_cont) 0 T₀)
  calc
    (∫ τ in (0 : ℝ)..T₀,
      radKernel μ lam₁ lam₂ lam₃ (T₀ - τ) *
        deriv (fun s : ℝ ↦ 2 * (A * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ))).re) τ)
      = ∫ τ in (0 : ℝ)..T₀, 2 * Complex.reCLM (A * g τ) := by
          simp_rw [hpt]
    _ = 2 * Complex.reCLM (∫ τ in (0 : ℝ)..T₀, A * g τ) := by
          rw [intervalIntegral.integral_const_mul, Complex.reCLM.intervalIntegral_comp_comm hint]
    _ = 2 * (A * ∫ τ in (0 : ℝ)..T₀, g τ).re := by
          rw [intervalIntegral.integral_const_mul]
          rfl
    _ = 2 * (A * ((ω : ℂ) *
          ((radXi μ lam₁ lam₂ lam₃ ω : ℂ) + Complex.I * (radXiBar μ lam₁ lam₂ lam₃ ω : ℂ)) *
          Complex.exp (Complex.I * (ω : ℂ) * (T₀ : ℂ)) +
          radTransient μ lam₁ lam₂ lam₃ ω T₀)).re := by
          rw [integral_radKernel_mul_exp hμ lam₁ lam₂ lam₃ ω T₀]
    _ = _ := by
          rw [mul_add, Complex.add_re]
          have hcomm :
              A * ((ω : ℂ) *
                ((radXi μ lam₁ lam₂ lam₃ ω : ℂ) + Complex.I * (radXiBar μ lam₁ lam₂ lam₃ ω : ℂ)) *
                Complex.exp (Complex.I * (ω : ℂ) * (T₀ : ℂ))) =
              (ω : ℂ) *
                ((radXi μ lam₁ lam₂ lam₃ ω : ℂ) + Complex.I * (radXiBar μ lam₁ lam₂ lam₃ ω : ℂ)) *
                A * Complex.exp (Complex.I * (ω : ℂ) * (T₀ : ℂ)) := by ring
          rw [hcomm]
          ring

private lemma radXiBar_eq_sq (μ lam₁ lam₂ lam₃ ω : ℝ) :
    radXiBar μ lam₁ lam₂ lam₃ ω =
      lam₁ * μ / (μ ^ 2 + ω ^ 2) +
        (lam₂ * (2 * μ ^ 3 + μ * ω ^ 2) + lam₃ * (2 * μ ^ 3 - μ * ω ^ 2)) /
          (4 * μ ^ 4 + (ω ^ 2) ^ 2) := by
  rw [radXiBar_def]
  ring

/-- Positive radiation damping `0 < radXiBar` for Table 1 parameters at `ω = 1`. -/
theorem radXiBar_table1_one_pos :
    0 < radXiBar (4 / 5) (-44 / 100) (62 / 100) (24 / 100) 1 := by
  rw [radXiBar_def]
  norm_num

/-- Positive radiation damping `0 < radXiBar` for Table 1 parameters at `ω = 78/100`. -/
theorem radXiBar_table1_wn_pos :
    0 < radXiBar (4 / 5) (-44 / 100) (62 / 100) (24 / 100) (78 / 100) := by
  rw [radXiBar_def]
  norm_num

/-- Positive radiation damping `0 < radXiBar` for Table 1 parameters at `ω = √2 * (78/100)`. -/
theorem radXiBar_table1_wo_pos :
    0 < radXiBar (4 / 5) (-44 / 100) (62 / 100) (24 / 100) (Real.sqrt 2 * (78 / 100)) := by
  rw [radXiBar_eq_sq]
  have hsq : (Real.sqrt 2 * (78 / 100)) ^ 2 = 2 * (78 / 100) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hsq]
  norm_num

/-- Positive radiation damping `0 < radXiBar` for exact ERA parameters at `ω = 1`. -/
theorem radXiBar_era_one_pos :
    0 < radXiBar (4 / 5) (-272 / 625) (1541 / 2500) (591 / 2500) 1 := by
  rw [radXiBar_def]
  norm_num

/-- Positive radiation damping `0 < radXiBar` for exact ERA parameters at `ω = 78/100`. -/
theorem radXiBar_era_wn_pos :
    0 < radXiBar (4 / 5) (-272 / 625) (1541 / 2500) (591 / 2500) (78 / 100) := by
  rw [radXiBar_def]
  norm_num

/-- Positive radiation damping `0 < radXiBar` for exact ERA parameters at `ω = √2 * (78/100)`. -/
theorem radXiBar_era_wo_pos :
    0 < radXiBar (4 / 5) (-272 / 625) (1541 / 2500) (591 / 2500) (Real.sqrt 2 * (78 / 100)) := by
  rw [radXiBar_eq_sq]
  have hsq : (Real.sqrt 2 * (78 / 100)) ^ 2 = 2 * (78 / 100) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hsq]
  norm_num

/-! ### Steady-state harvesting voltage ODE -/

/-- Steady-state voltage response `v(t)` across the resistive load driven by harmonic buoy
motion `a₀ cos (Ω t - ψ₀)`. -/
noncomputable def steadyVoltage (Ω θ a₀ ψ₀ t : ℝ) : ℝ :=
  (Ω ^ 2 / (Ω ^ 2 + θ ^ 2)) * a₀ * Real.cos (Ω * t - ψ₀) -
    (Ω * θ / (Ω ^ 2 + θ ^ 2)) * a₀ * Real.sin (Ω * t - ψ₀)

/-- Definitional unfolding of `steadyVoltage`. -/
theorem steadyVoltage_def (Ω θ a₀ ψ₀ t : ℝ) :
    steadyVoltage Ω θ a₀ ψ₀ t =
      (Ω ^ 2 / (Ω ^ 2 + θ ^ 2)) * a₀ * Real.cos (Ω * t - ψ₀) -
        (Ω * θ / (Ω ^ 2 + θ ^ 2)) * a₀ * Real.sin (Ω * t - ψ₀) :=
  rfl

/-- Evaluation of `steadyVoltage`. -/
@[simp, grind =]
theorem steadyVoltage_apply (Ω θ a₀ ψ₀ t : ℝ) :
    steadyVoltage Ω θ a₀ ψ₀ t =
      (Ω ^ 2 / (Ω ^ 2 + θ ^ 2)) * a₀ * Real.cos (Ω * t - ψ₀) -
        (Ω * θ / (Ω ^ 2 + θ ^ 2)) * a₀ * Real.sin (Ω * t - ψ₀) :=
  rfl

/-- Derivative of the harmonic displacement `t ↦ a₀ cos (Ω t - ψ₀)`. -/
theorem hasDerivAt_harmonicDisplacement (Ω a₀ ψ₀ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a₀ * Real.cos (Ω * s - ψ₀)) (-Ω * a₀ * Real.sin (Ω * t - ψ₀)) t := by
  have harg : HasDerivAt (fun s : ℝ ↦ Ω * s - ψ₀) Ω t := by
    simpa using ((hasDerivAt_id t).const_mul Ω).sub_const ψ₀
  exact ((harg.cos).const_mul a₀).congr_deriv (by ring)

/-- `deriv` evaluation for `t ↦ a₀ cos (Ω t - ψ₀)`. -/
theorem deriv_harmonicDisplacement (Ω a₀ ψ₀ t : ℝ) :
    deriv (fun s : ℝ ↦ a₀ * Real.cos (Ω * s - ψ₀)) t = -Ω * a₀ * Real.sin (Ω * t - ψ₀) :=
  (hasDerivAt_harmonicDisplacement Ω a₀ ψ₀ t).deriv

/-- `steadyVoltage` satisfies the linear circuit ODE `v' + θ v = Y'` for
`Y(t) = a₀ cos (Ω t - ψ₀)` whenever `Ω ^ 2 + θ ^ 2 ≠ 0`. -/
theorem hasDerivAt_steadyVoltage {Ω θ : ℝ} (h : Ω ^ 2 + θ ^ 2 ≠ 0) (a₀ ψ₀ t : ℝ) :
    HasDerivAt (steadyVoltage Ω θ a₀ ψ₀)
      (-Ω * a₀ * Real.sin (Ω * t - ψ₀) - θ * steadyVoltage Ω θ a₀ ψ₀ t) t := by
  have harg : HasDerivAt (fun s : ℝ ↦ Ω * s - ψ₀) Ω t := by
    simpa using ((hasDerivAt_id t).const_mul Ω).sub_const ψ₀
  have hcos :
      HasDerivAt (fun s : ℝ ↦ (Ω ^ 2 / (Ω ^ 2 + θ ^ 2)) * a₀ * Real.cos (Ω * s - ψ₀))
        ((Ω ^ 2 / (Ω ^ 2 + θ ^ 2)) * a₀ * (-Real.sin (Ω * t - ψ₀) * Ω)) t :=
    (harg.cos).const_mul _
  have hsin :
      HasDerivAt (fun s : ℝ ↦ (Ω * θ / (Ω ^ 2 + θ ^ 2)) * a₀ * Real.sin (Ω * s - ψ₀))
        ((Ω * θ / (Ω ^ 2 + θ ^ 2)) * a₀ * (Real.cos (Ω * t - ψ₀) * Ω)) t :=
    (harg.sin).const_mul _
  refine (hcos.sub hsin).congr_deriv ?_
  rw [steadyVoltage_def]
  field_simp
  ring

/-- `steadyVoltage` satisfies `HasDerivAt (steadyVoltage Ω θ a₀ ψ₀) (Y' t - θ v t) t` where
`Y' = deriv (fun s ↦ a₀ cos (Ω s - ψ₀))`. -/
theorem hasDerivAt_steadyVoltage_deriv {Ω θ : ℝ} (h : Ω ^ 2 + θ ^ 2 ≠ 0) (a₀ ψ₀ t : ℝ) :
    HasDerivAt (steadyVoltage Ω θ a₀ ψ₀)
      (deriv (fun s : ℝ ↦ a₀ * Real.cos (Ω * s - ψ₀)) t - θ * steadyVoltage Ω θ a₀ ψ₀ t) t := by
  rw [deriv_harmonicDisplacement]
  exact hasDerivAt_steadyVoltage h a₀ ψ₀ t

/-! ### Trigonometric orthogonality, averaged power, and capture width ratio -/

private lemma periodAvg_comp_mul {Ω : ℝ} (hΩ : 0 < Ω) (g : ℝ → ℝ) :
    (Ω / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), g (Ω * t) =
      (1 / (2 * Real.pi)) * ∫ u in (0 : ℝ)..(2 * Real.pi), g u := by
  have hΩ_ne : Ω ≠ 0 := hΩ.ne'
  have hmul :
      Ω * ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), g (Ω * t) =
        ∫ u in (0 : ℝ)..(2 * Real.pi), g u := by
    have h := intervalIntegral.mul_integral_comp_mul_left (f := g) (a := 0)
      (b := 2 * Real.pi / Ω) Ω
    rw [mul_zero, mul_div_cancel₀ _ hΩ_ne] at h
    exact h
  calc
    (Ω / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), g (Ω * t)
      = (1 / (2 * Real.pi)) * (Ω * ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), g (Ω * t)) := by ring
    _ = (1 / (2 * Real.pi)) * ∫ u in (0 : ℝ)..(2 * Real.pi), g u := by rw [hmul]

private lemma integral_cos_int_mul_sub_two_pi {n : ℤ} (hn : n ≠ 0) (φ : ℝ) :
    ∫ u in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * u - φ) = 0 := by
  have hn_real : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hmul :
      (n : ℝ) * ∫ u in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * u - φ) =
        ∫ x in ((n : ℝ) * 0 - φ)..((n : ℝ) * (2 * Real.pi) - φ), Real.cos x :=
    intervalIntegral.mul_integral_comp_mul_sub (f := Real.cos) (n : ℝ) φ
  rw [mul_zero, zero_sub, integral_cos] at hmul
  have hper : Real.sin ((n : ℝ) * (2 * Real.pi) - φ) = Real.sin (-φ) := by
    have harg : (n : ℝ) * (2 * Real.pi) - φ = -φ + (n : ℝ) * (2 * Real.pi) := by ring
    rw [harg]
    exact Real.sin_periodic.int_mul n (-φ)
  rw [hper, sub_self] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left hn_real

/-- Period-average mean square of a nonzero integer harmonic `sin (k (Ω t) - φ)`. -/
theorem periodAvg_sin_sq {Ω : ℝ} (hΩ : 0 < Ω) {k : ℕ} (hk : 1 ≤ k) (φ : ℝ) :
    (Ω / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), Real.sin ((k : ℝ) * (Ω * t) - φ) ^ 2 =
      1 / 2 := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [periodAvg_comp_mul hΩ (fun u ↦ Real.sin ((k : ℝ) * u - φ) ^ 2)]
  have hmul :
      (k : ℝ) * ∫ u in (0 : ℝ)..(2 * Real.pi), Real.sin ((k : ℝ) * u - φ) ^ 2 =
        ∫ x in ((k : ℝ) * 0 - φ)..((k : ℝ) * (2 * Real.pi) - φ), Real.sin x ^ 2 :=
    intervalIntegral.mul_integral_comp_mul_sub (f := fun x ↦ Real.sin x ^ 2) (k : ℝ) φ
  rw [mul_zero, zero_sub, integral_sin_sq] at hmul
  have harg : (k : ℝ) * (2 * Real.pi) - φ = -φ + (k : ℝ) * (2 * Real.pi) := by ring
  have hsin : Real.sin ((k : ℝ) * (2 * Real.pi) - φ) = Real.sin (-φ) := by
    rw [harg]
    exact Real.sin_periodic.nat_mul k (-φ)
  have hcos : Real.cos ((k : ℝ) * (2 * Real.pi) - φ) = Real.cos (-φ) := by
    rw [harg]
    exact Real.cos_periodic.nat_mul k (-φ)
  rw [hsin, hcos] at hmul
  have hint : ∫ u in (0 : ℝ)..(2 * Real.pi), Real.sin ((k : ℝ) * u - φ) ^ 2 = Real.pi := by
    apply mul_left_cancel₀ hk_ne
    calc
      (k : ℝ) * ∫ u in (0 : ℝ)..(2 * Real.pi), Real.sin ((k : ℝ) * u - φ) ^ 2
        = (Real.sin (-φ) * Real.cos (-φ) - Real.sin (-φ) * Real.cos (-φ) +
            ((k : ℝ) * (2 * Real.pi) - φ) - -φ) / 2 := hmul
      _ = (k : ℝ) * Real.pi := by ring
  rw [hint]
  field_simp

/-- Period-average orthogonality of distinct nonzero integer harmonics
`sin (j (Ω t) - φ₁)` and `sin (k (Ω t) - φ₂)`. -/
theorem periodAvg_sin_mul_sin_eq_zero {Ω : ℝ} (hΩ : 0 < Ω) {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hjk : j ≠ k) (φ₁ φ₂ : ℝ) :
    (Ω / (2 * Real.pi)) *
        ∫ t in (0 : ℝ)..(2 * Real.pi / Ω),
          Real.sin ((j : ℝ) * (Ω * t) - φ₁) * Real.sin ((k : ℝ) * (Ω * t) - φ₂) =
      0 := by
  rw [periodAvg_comp_mul hΩ
    (fun u ↦ Real.sin ((j : ℝ) * u - φ₁) * Real.sin ((k : ℝ) * u - φ₂))]
  have hprod :
      ∀ u : ℝ,
        Real.sin ((j : ℝ) * u - φ₁) * Real.sin ((k : ℝ) * u - φ₂) =
          (Real.cos (((j : ℤ) - (k : ℤ) : ℤ) * u - (φ₁ - φ₂)) -
            Real.cos (((j : ℤ) + (k : ℤ) : ℤ) * u - (φ₁ + φ₂))) / 2 := by
    intro u
    have h1 :
        ((j : ℤ) - (k : ℤ) : ℤ) * u - (φ₁ - φ₂) =
          ((j : ℝ) * u - φ₁) - ((k : ℝ) * u - φ₂) := by
      push_cast
      ring
    have h2 :
        ((j : ℤ) + (k : ℤ) : ℤ) * u - (φ₁ + φ₂) =
          ((j : ℝ) * u - φ₁) + ((k : ℝ) * u - φ₂) := by
      push_cast
      ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]
    ring
  simp_rw [hprod, div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
    (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))]
  have hdiff : (j : ℤ) - (k : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hjk)
  have hsum : (j : ℤ) + (k : ℤ) ≠ 0 := by omega
  rw [integral_cos_int_mul_sub_two_pi hdiff, integral_cos_int_mul_sub_two_pi hsum]
  ring

/-- Normalized period-averaged absorbed power `P_{avg} = (Ω / (2π)) ∫₀^{2π/Ω} δ₂ (Y'(t))² dt`. -/
noncomputable def avgPower (Ω δ₂ : ℝ) (Y' : ℝ → ℝ) : ℝ :=
  (Ω / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), δ₂ * Y' t ^ 2

/-- Definitional unfolding of `avgPower`. -/
theorem avgPower_def (Ω δ₂ : ℝ) (Y' : ℝ → ℝ) :
    avgPower Ω δ₂ Y' =
      (Ω / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), δ₂ * Y' t ^ 2 :=
  rfl

/-- Evaluation of `avgPower`. -/
@[simp, grind =]
theorem avgPower_apply (Ω δ₂ : ℝ) (Y' : ℝ → ℝ) :
    avgPower Ω δ₂ Y' =
      (Ω / (2 * Real.pi)) * (δ₂ * ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), Y' t ^ 2) := by
  simp [avgPower_def]

/-- Nonnegativity of `avgPower` for positive frequency `Ω` and nonnegative damping `δ₂`. -/
theorem avgPower_nonneg {Ω δ₂ : ℝ} (hΩ : 0 < Ω) (hδ₂ : 0 ≤ δ₂) (Y' : ℝ → ℝ) :
    0 ≤ avgPower Ω δ₂ Y' := by
  rw [avgPower_def]
  have hb : (0 : ℝ) ≤ 2 * Real.pi / Ω := by positivity
  have hint : 0 ≤ ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), δ₂ * Y' t ^ 2 :=
    intervalIntegral.integral_nonneg hb (fun t _ ↦ by positivity)
  positivity

private lemma avgPower_three_harmonics {Ω : ℝ} (hΩ : 0 < Ω) (δ₂ A₁ A₂ A₃ φ₁ φ₂ φ₃ : ℝ)
    {j₁ j₂ j₃ : ℕ} (hj₁ : 1 ≤ j₁) (hj₂ : 1 ≤ j₂) (hj₃ : 1 ≤ j₃)
    (h12 : j₁ ≠ j₂) (h13 : j₁ ≠ j₃) (h23 : j₂ ≠ j₃) :
    avgPower Ω δ₂ (fun t ↦
      A₁ * Real.sin ((j₁ : ℝ) * (Ω * t) - φ₁) +
        A₂ * Real.sin ((j₂ : ℝ) * (Ω * t) - φ₂) +
        A₃ * Real.sin ((j₃ : ℝ) * (Ω * t) - φ₃)) =
      δ₂ * (A₁ ^ 2 / 2 + A₂ ^ 2 / 2 + A₃ ^ 2 / 2) := by
  let s₁ : ℝ → ℝ := fun t ↦ Real.sin ((j₁ : ℝ) * (Ω * t) - φ₁)
  let s₂ : ℝ → ℝ := fun t ↦ Real.sin ((j₂ : ℝ) * (Ω * t) - φ₂)
  let s₃ : ℝ → ℝ := fun t ↦ Real.sin ((j₃ : ℝ) * (Ω * t) - φ₃)
  have hs₁ : Continuous s₁ := by dsimp [s₁]; fun_prop
  have hs₂ : Continuous s₂ := by dsimp [s₂]; fun_prop
  have hs₃ : Continuous s₃ := by dsimp [s₃]; fun_prop
  have hexp :
      ∀ t : ℝ,
        (A₁ * s₁ t + A₂ * s₂ t + A₃ * s₃ t) ^ 2 =
          A₁ ^ 2 * s₁ t ^ 2 + A₂ ^ 2 * s₂ t ^ 2 + A₃ ^ 2 * s₃ t ^ 2 +
            2 * A₁ * A₂ * (s₁ t * s₂ t) + 2 * A₁ * A₃ * (s₁ t * s₃ t) +
            2 * A₂ * A₃ * (s₂ t * s₃ t) := fun t ↦ by ring
  have hi1 : IntervalIntegrable (fun t ↦ A₁ ^ 2 * s₁ t ^ 2) MeasureTheory.volume 0
      (2 * Real.pi / Ω) := (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi / Ω))
  have hi2 : IntervalIntegrable (fun t ↦ A₂ ^ 2 * s₂ t ^ 2) MeasureTheory.volume 0
      (2 * Real.pi / Ω) := (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi / Ω))
  have hi3 : IntervalIntegrable (fun t ↦ A₃ ^ 2 * s₃ t ^ 2) MeasureTheory.volume 0
      (2 * Real.pi / Ω) := (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi / Ω))
  have hi12 : IntervalIntegrable (fun t ↦ 2 * A₁ * A₂ * (s₁ t * s₂ t)) MeasureTheory.volume 0
      (2 * Real.pi / Ω) := (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi / Ω))
  have hi13 : IntervalIntegrable (fun t ↦ 2 * A₁ * A₃ * (s₁ t * s₃ t)) MeasureTheory.volume 0
      (2 * Real.pi / Ω) := (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi / Ω))
  have hi23 : IntervalIntegrable (fun t ↦ 2 * A₂ * A₃ * (s₂ t * s₃ t)) MeasureTheory.volume 0
      (2 * Real.pi / Ω) := (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi / Ω))
  rw [avgPower_apply]
  change (Ω / (2 * Real.pi)) *
      (δ₂ * ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), (A₁ * s₁ t + A₂ * s₂ t + A₃ * s₃ t) ^ 2) =
    δ₂ * (A₁ ^ 2 / 2 + A₂ ^ 2 / 2 + A₃ ^ 2 / 2)
  simp_rw [hexp]
  rw [intervalIntegral.integral_add ((((hi1.add hi2).add hi3).add hi12).add hi13) hi23,
    intervalIntegral.integral_add (((hi1.add hi2).add hi3).add hi12) hi13,
    intervalIntegral.integral_add ((hi1.add hi2).add hi3) hi12,
    intervalIntegral.integral_add (hi1.add hi2) hi3,
    intervalIntegral.integral_add hi1 hi2]
  simp_rw [intervalIntegral.integral_const_mul]
  have hp1 : (Ω / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), s₁ t ^ 2 = 1 / 2 :=
    periodAvg_sin_sq hΩ hj₁ φ₁
  have hp2 : (Ω / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), s₂ t ^ 2 = 1 / 2 :=
    periodAvg_sin_sq hΩ hj₂ φ₂
  have hp3 : (Ω / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), s₃ t ^ 2 = 1 / 2 :=
    periodAvg_sin_sq hΩ hj₃ φ₃
  have hp12 : (Ω / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), s₁ t * s₂ t = 0 :=
    periodAvg_sin_mul_sin_eq_zero hΩ hj₁ hj₂ h12 φ₁ φ₂
  have hp13 : (Ω / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), s₁ t * s₃ t = 0 :=
    periodAvg_sin_mul_sin_eq_zero hΩ hj₁ hj₃ h13 φ₁ φ₃
  have hp23 : (Ω / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), s₂ t * s₃ t = 0 :=
    periodAvg_sin_mul_sin_eq_zero hΩ hj₂ hj₃ h23 φ₂ φ₃
  calc
    (Ω / (2 * Real.pi)) *
        (δ₂ * ((A₁ ^ 2 * ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), s₁ t ^ 2) +
          (A₂ ^ 2 * ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), s₂ t ^ 2) +
          (A₃ ^ 2 * ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), s₃ t ^ 2) +
          (2 * A₁ * A₂ * ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), s₁ t * s₂ t) +
          (2 * A₁ * A₃ * ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), s₁ t * s₃ t) +
          (2 * A₂ * A₃ * ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), s₂ t * s₃ t)))
      = δ₂ * (A₁ ^ 2 * ((Ω / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), s₁ t ^ 2) +
          A₂ ^ 2 * ((Ω / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), s₂ t ^ 2) +
          A₃ ^ 2 * ((Ω / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), s₃ t ^ 2) +
          2 * A₁ * A₂ *
            ((Ω / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), s₁ t * s₂ t) +
          2 * A₁ * A₃ *
            ((Ω / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), s₁ t * s₃ t) +
          2 * A₂ * A₃ *
            ((Ω / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), s₂ t * s₃ t)) := by ring
    _ = δ₂ * (A₁ ^ 2 * (1 / 2) + A₂ ^ 2 * (1 / 2) + A₃ ^ 2 * (1 / 2) +
          2 * A₁ * A₂ * 0 + 2 * A₁ * A₃ * 0 + 2 * A₂ * A₃ * 0) := by
          rw [hp1, hp2, hp3, hp12, hp13, hp23]
    _ = _ := by ring

/-- Leading-order steady-state intra-well displacement response `Y(t)`. -/
noncomputable def intraWellResponse (a₀ Ω ψ₀ η ω₀ t : ℝ) : ℝ :=
  a₀ * Real.cos (Ω * t - ψ₀) +
    (η / (2 * ω₀ ^ 2)) * (-a₀ ^ 2 + (a₀ ^ 2 / 3) * Real.cos (2 * Ω * t - 2 * ψ₀))

/-- Definitional unfolding of `intraWellResponse`. -/
theorem intraWellResponse_def (a₀ Ω ψ₀ η ω₀ t : ℝ) :
    intraWellResponse a₀ Ω ψ₀ η ω₀ t =
      a₀ * Real.cos (Ω * t - ψ₀) +
        (η / (2 * ω₀ ^ 2)) * (-a₀ ^ 2 + (a₀ ^ 2 / 3) * Real.cos (2 * Ω * t - 2 * ψ₀)) :=
  rfl

/-- Evaluation of `intraWellResponse`. -/
@[simp, grind =]
theorem intraWellResponse_apply (a₀ Ω ψ₀ η ω₀ t : ℝ) :
    intraWellResponse a₀ Ω ψ₀ η ω₀ t =
      a₀ * Real.cos (Ω * t - ψ₀) +
        (η / (2 * ω₀ ^ 2)) * (-(a₀ ^ 2) + (a₀ ^ 2 / 3) * Real.cos (2 * Ω * t - 2 * ψ₀)) := by
  simp [intraWellResponse_def]

/-- Exact derivative of `intraWellResponse`. -/
theorem hasDerivAt_intraWellResponse (a₀ Ω ψ₀ η ω₀ t : ℝ) :
    HasDerivAt (intraWellResponse a₀ Ω ψ₀ η ω₀)
      ((-a₀ * Ω) * Real.sin ((1 : ℕ) * (Ω * t) - ψ₀) +
        (-(η * Ω * a₀ ^ 2 / (3 * ω₀ ^ 2))) * Real.sin ((2 : ℕ) * (Ω * t) - 2 * ψ₀) +
        0 * Real.sin ((3 : ℕ) * (Ω * t) - 0)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Ω * s - ψ₀) Ω t := by
    simpa using ((hasDerivAt_id t).const_mul Ω).sub_const ψ₀
  have h2 : HasDerivAt (fun s : ℝ ↦ 2 * Ω * s - 2 * ψ₀) (2 * Ω) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * Ω)).sub_const (2 * ψ₀)
  have hd1 :
      HasDerivAt (fun s : ℝ ↦ a₀ * Real.cos (Ω * s - ψ₀))
        (a₀ * (-Real.sin (Ω * t - ψ₀) * Ω)) t :=
    (h1.cos).const_mul a₀
  have hd2 :
      HasDerivAt (fun s : ℝ ↦ (η / (2 * ω₀ ^ 2)) *
          (-a₀ ^ 2 + (a₀ ^ 2 / 3) * Real.cos (2 * Ω * s - 2 * ψ₀)))
        ((η / (2 * ω₀ ^ 2)) * ((a₀ ^ 2 / 3) * (-Real.sin (2 * Ω * t - 2 * ψ₀) * (2 * Ω)))) t :=
    ((((h2.cos).const_mul (a₀ ^ 2 / 3)).const_add (-a₀ ^ 2)).const_mul (η / (2 * ω₀ ^ 2)))
  have hfn :
      intraWellResponse a₀ Ω ψ₀ η ω₀ = fun s ↦
        a₀ * Real.cos (Ω * s - ψ₀) +
          (η / (2 * ω₀ ^ 2)) * (-a₀ ^ 2 + (a₀ ^ 2 / 3) * Real.cos (2 * Ω * s - 2 * ψ₀)) :=
    funext (intraWellResponse_def a₀ Ω ψ₀ η ω₀)
  rw [hfn]
  refine (hd1.add hd2).congr_deriv ?_
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat, zero_mul, add_zero]
  have harg : (2 : ℝ) * (Ω * t) - 2 * ψ₀ = 2 * Ω * t - 2 * ψ₀ := by ring
  rw [harg]
  ring

/-- Exact period-averaged absorbed power for the steady-state intra-well response. -/
theorem avgPower_intraWellResponse {Ω ω₀ : ℝ} (hΩ : 0 < Ω) (hω₀ : ω₀ ≠ 0)
    (a₀ ψ₀ η δ₂ : ℝ) :
    avgPower Ω δ₂ (deriv (intraWellResponse a₀ Ω ψ₀ η ω₀)) =
      δ₂ * (Ω ^ 2 * a₀ ^ 2 / 2 + η ^ 2 * Ω ^ 2 * a₀ ^ 4 / (18 * ω₀ ^ 4)) := by
  have hderiv :
      deriv (intraWellResponse a₀ Ω ψ₀ η ω₀) =
        fun t ↦
          (-a₀ * Ω) * Real.sin ((1 : ℕ) * (Ω * t) - ψ₀) +
            (-(η * Ω * a₀ ^ 2 / (3 * ω₀ ^ 2))) * Real.sin ((2 : ℕ) * (Ω * t) - 2 * ψ₀) +
            0 * Real.sin ((3 : ℕ) * (Ω * t) - 0) := by
    ext t
    exact (hasDerivAt_intraWellResponse a₀ Ω ψ₀ η ω₀ t).deriv
  rw [hderiv, avgPower_three_harmonics hΩ δ₂ (-a₀ * Ω) (-(η * Ω * a₀ ^ 2 / (3 * ω₀ ^ 2))) 0
    ψ₀ (2 * ψ₀) 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  field_simp
  ring

/-- Three-harmonic odd cosine response
`R₁ cos (Ω t - ψ₀) + R₃ cos (3(Ω t - ψ₀)) + R₅ cos (5(Ω t - ψ₀))`. -/
noncomputable def oddHarmonicResponse (R₁ R₃ R₅ Ω ψ₀ t : ℝ) : ℝ :=
  R₁ * Real.cos (Ω * t - ψ₀) +
    R₃ * Real.cos (3 * (Ω * t - ψ₀)) +
    R₅ * Real.cos (5 * (Ω * t - ψ₀))

/-- Definitional unfolding of `oddHarmonicResponse`. -/
theorem oddHarmonicResponse_def (R₁ R₃ R₅ Ω ψ₀ t : ℝ) :
    oddHarmonicResponse R₁ R₃ R₅ Ω ψ₀ t =
      R₁ * Real.cos (Ω * t - ψ₀) +
        R₃ * Real.cos (3 * (Ω * t - ψ₀)) +
        R₅ * Real.cos (5 * (Ω * t - ψ₀)) :=
  rfl

/-- Evaluation of `oddHarmonicResponse`. -/
@[simp, grind =]
theorem oddHarmonicResponse_apply (R₁ R₃ R₅ Ω ψ₀ t : ℝ) :
    oddHarmonicResponse R₁ R₃ R₅ Ω ψ₀ t =
      R₁ * Real.cos (Ω * t - ψ₀) +
        R₃ * Real.cos (3 * (Ω * t - ψ₀)) +
        R₅ * Real.cos (5 * (Ω * t - ψ₀)) :=
  rfl

/-- Exact derivative of `oddHarmonicResponse`. -/
theorem hasDerivAt_oddHarmonicResponse (R₁ R₃ R₅ Ω ψ₀ t : ℝ) :
    HasDerivAt (oddHarmonicResponse R₁ R₃ R₅ Ω ψ₀)
      ((-R₁ * Ω) * Real.sin ((1 : ℕ) * (Ω * t) - ψ₀) +
        (-3 * R₃ * Ω) * Real.sin ((3 : ℕ) * (Ω * t) - 3 * ψ₀) +
        (-5 * R₅ * Ω) * Real.sin ((5 : ℕ) * (Ω * t) - 5 * ψ₀)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Ω * s - ψ₀) Ω t := by
    simpa using ((hasDerivAt_id t).const_mul Ω).sub_const ψ₀
  have h3 : HasDerivAt (fun s : ℝ ↦ 3 * (Ω * s - ψ₀)) (3 * Ω) t := by
    simpa using h1.const_mul 3
  have h5 : HasDerivAt (fun s : ℝ ↦ 5 * (Ω * s - ψ₀)) (5 * Ω) t := by
    simpa using h1.const_mul 5
  have hd1 :
      HasDerivAt (fun s : ℝ ↦ R₁ * Real.cos (Ω * s - ψ₀))
        (R₁ * (-Real.sin (Ω * t - ψ₀) * Ω)) t :=
    (h1.cos).const_mul R₁
  have hd3 :
      HasDerivAt (fun s : ℝ ↦ R₃ * Real.cos (3 * (Ω * s - ψ₀)))
        (R₃ * (-Real.sin (3 * (Ω * t - ψ₀)) * (3 * Ω))) t :=
    (h3.cos).const_mul R₃
  have hd5 :
      HasDerivAt (fun s : ℝ ↦ R₅ * Real.cos (5 * (Ω * s - ψ₀)))
        (R₅ * (-Real.sin (5 * (Ω * t - ψ₀)) * (5 * Ω))) t :=
    (h5.cos).const_mul R₅
  have hfn :
      oddHarmonicResponse R₁ R₃ R₅ Ω ψ₀ = fun s ↦
        R₁ * Real.cos (Ω * s - ψ₀) +
          R₃ * Real.cos (3 * (Ω * s - ψ₀)) +
          R₅ * Real.cos (5 * (Ω * s - ψ₀)) :=
    funext (oddHarmonicResponse_def R₁ R₃ R₅ Ω ψ₀)
  rw [hfn]
  refine ((hd1.add hd3).add hd5).congr_deriv ?_
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat]
  have ha3 : (3 : ℝ) * (Ω * t) - 3 * ψ₀ = 3 * (Ω * t - ψ₀) := by ring
  have ha5 : (5 : ℝ) * (Ω * t) - 5 * ψ₀ = 5 * (Ω * t - ψ₀) := by ring
  rw [ha3, ha5]
  ring

/-- Exact period-averaged absorbed power for a general three-odd-harmonic response. -/
theorem avgPower_oddHarmonicResponse {Ω : ℝ} (hΩ : 0 < Ω) (R₁ R₃ R₅ ψ₀ δ₂ : ℝ) :
    avgPower Ω δ₂ (deriv (oddHarmonicResponse R₁ R₃ R₅ Ω ψ₀)) =
      (δ₂ * Ω ^ 2 / 2) * (R₁ ^ 2 + 9 * R₃ ^ 2 + 25 * R₅ ^ 2) := by
  have hderiv :
      deriv (oddHarmonicResponse R₁ R₃ R₅ Ω ψ₀) =
        fun t ↦
          (-R₁ * Ω) * Real.sin ((1 : ℕ) * (Ω * t) - ψ₀) +
            (-3 * R₃ * Ω) * Real.sin ((3 : ℕ) * (Ω * t) - 3 * ψ₀) +
            (-5 * R₅ * Ω) * Real.sin ((5 : ℕ) * (Ω * t) - 5 * ψ₀) := by
    ext t
    exact (hasDerivAt_oddHarmonicResponse R₁ R₃ R₅ Ω ψ₀ t).deriv
  rw [hderiv, avgPower_three_harmonics hΩ δ₂ (-R₁ * Ω) (-3 * R₃ * Ω) (-5 * R₅ * Ω)
    ψ₀ (3 * ψ₀) (5 * ψ₀) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  ring

/-- Steady-state inter-well displacement response `Y(t)` up to the fifth harmonic. -/
noncomputable def interWellResponse (a₀ Ω ψ₀ γ ωn t : ℝ) : ℝ :=
  a₀ * Real.cos (Ω * t - ψ₀) +
    (γ / (32 * ωn ^ 2) * a₀ ^ 3 + 3 * γ ^ 2 / (1024 * ωn ^ 4) * a₀ ^ 5) *
      Real.cos (3 * (Ω * t - ψ₀)) +
    (γ ^ 2 / (1024 * ωn ^ 4) * a₀ ^ 5) * Real.cos (5 * (Ω * t - ψ₀))

/-- Definitional unfolding of `interWellResponse`. -/
theorem interWellResponse_def (a₀ Ω ψ₀ γ ωn t : ℝ) :
    interWellResponse a₀ Ω ψ₀ γ ωn t =
      a₀ * Real.cos (Ω * t - ψ₀) +
        (γ / (32 * ωn ^ 2) * a₀ ^ 3 + 3 * γ ^ 2 / (1024 * ωn ^ 4) * a₀ ^ 5) *
          Real.cos (3 * (Ω * t - ψ₀)) +
        (γ ^ 2 / (1024 * ωn ^ 4) * a₀ ^ 5) * Real.cos (5 * (Ω * t - ψ₀)) :=
  rfl

/-- Evaluation of `interWellResponse`. -/
@[simp, grind =]
theorem interWellResponse_apply (a₀ Ω ψ₀ γ ωn t : ℝ) :
    interWellResponse a₀ Ω ψ₀ γ ωn t =
      a₀ * Real.cos (Ω * t - ψ₀) +
        (γ / (32 * ωn ^ 2) * a₀ ^ 3 + 3 * γ ^ 2 / (1024 * ωn ^ 4) * a₀ ^ 5) *
          Real.cos (3 * (Ω * t - ψ₀)) +
        (γ ^ 2 / (1024 * ωn ^ 4) * a₀ ^ 5) * Real.cos (5 * (Ω * t - ψ₀)) :=
  rfl

/-- Identification of `interWellResponse` as an `oddHarmonicResponse`. -/
theorem interWellResponse_eq_oddHarmonicResponse (a₀ Ω ψ₀ γ ωn : ℝ) :
    interWellResponse a₀ Ω ψ₀ γ ωn =
      oddHarmonicResponse a₀
        (γ / (32 * ωn ^ 2) * a₀ ^ 3 + 3 * γ ^ 2 / (1024 * ωn ^ 4) * a₀ ^ 5)
        (γ ^ 2 / (1024 * ωn ^ 4) * a₀ ^ 5) Ω ψ₀ :=
  rfl

/-- Exact period-averaged absorbed power for the steady-state inter-well response. -/
theorem avgPower_interWellResponse {Ω ωn : ℝ} (hΩ : 0 < Ω) (hωn : ωn ≠ 0)
    (a₀ ψ₀ γ δ₂ : ℝ) :
    avgPower Ω δ₂ (deriv (interWellResponse a₀ Ω ψ₀ γ ωn)) =
      δ₂ * (Ω ^ 2 * a₀ ^ 2 / 2 + 9 * γ ^ 2 * Ω ^ 2 * a₀ ^ 6 / (2048 * ωn ^ 4)) +
        δ₂ * Ω ^ 2 * (27 * γ ^ 3 * a₀ ^ 8 / (32768 * ωn ^ 6) +
          53 * γ ^ 4 * a₀ ^ 10 / (1048576 * ωn ^ 8)) := by
  rw [interWellResponse_eq_oddHarmonicResponse, avgPower_oddHarmonicResponse hΩ]
  field_simp
  ring

/-- Capture width ratio `CWR = 6 (m + m_∞) Ω / (ρ R A_wave²) P_{avg}` for a hemispherical buoy. -/
noncomputable def captureWidthRatio (m mInf Ω ρ R Awave Pavg : ℝ) : ℝ :=
  6 * (m + mInf) * Ω / (ρ * R * Awave ^ 2) * Pavg

/-- Definitional unfolding of `captureWidthRatio`. -/
theorem captureWidthRatio_def (m mInf Ω ρ R Awave Pavg : ℝ) :
    captureWidthRatio m mInf Ω ρ R Awave Pavg =
      6 * (m + mInf) * Ω / (ρ * R * Awave ^ 2) * Pavg :=
  rfl

/-- Evaluation of `captureWidthRatio`. -/
@[simp, grind =]
theorem captureWidthRatio_apply (m mInf Ω ρ R Awave Pavg : ℝ) :
    captureWidthRatio m mInf Ω ρ R Awave Pavg =
      6 * (m + mInf) * Ω / (ρ * R * Awave ^ 2) * Pavg :=
  rfl

/-- Nonnegativity of `captureWidthRatio` under physical parameter sign conditions. -/
theorem captureWidthRatio_nonneg {m mInf Ω ρ R Pavg : ℝ} (hm : 0 ≤ m) (hmInf : 0 ≤ mInf)
    (hΩ : 0 ≤ Ω) (hρ : 0 ≤ ρ) (hR : 0 ≤ R) (hP : 0 ≤ Pavg) (Awave : ℝ) :
    0 ≤ captureWidthRatio m mInf Ω ρ R Awave Pavg := by
  rw [captureWidthRatio_def]
  positivity

/-- Monotonicity of `captureWidthRatio` with respect to `Pavg`. -/
theorem captureWidthRatio_mono_avgPower {m mInf Ω ρ R : ℝ} (hm : 0 ≤ m) (hmInf : 0 ≤ mInf)
    (hΩ : 0 ≤ Ω) (hρ : 0 ≤ ρ) (hR : 0 ≤ R) (Awave : ℝ) {P₁ P₂ : ℝ} (hP : P₁ ≤ P₂) :
    captureWidthRatio m mInf Ω ρ R Awave P₁ ≤ captureWidthRatio m mInf Ω ρ R Awave P₂ := by
  rw [captureWidthRatio_def, captureWidthRatio_def]
  exact mul_le_mul_of_nonneg_left hP (by positivity)

/-- `captureWidthRatio` is monotone in its `Pavg` argument. -/
theorem monotone_captureWidthRatio {m mInf Ω ρ R : ℝ} (hm : 0 ≤ m) (hmInf : 0 ≤ mInf)
    (hΩ : 0 ≤ Ω) (hρ : 0 ≤ ρ) (hR : 0 ≤ R) (Awave : ℝ) :
    Monotone (captureWidthRatio m mInf Ω ρ R Awave) :=
  fun _ _ hP ↦ captureWidthRatio_mono_avgPower hm hmInf hΩ hρ hR Awave hP

end Papers.arxiv_2202_00351

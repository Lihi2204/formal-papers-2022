module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Jeltsema, "Time-Varying Capacitors
   as Lossless Two-Port Devices", arXiv:2210.14057, https://arxiv.org/abs/2210.14057. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14057.OnePortPassivity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Apparent Energy Harvesting in a Cyclic Rotating-Plate Capacitor

This module formalizes Section 4.3 of Dimitri Jeltsema, *Time-Varying Capacitors as Lossless
Two-Port Devices* (`arXiv:2210.14057v1`), proving all results under standard Lean axioms on
real-valued functions and Lebesgue interval integrals.

For the rotating-plate variable capacitor $C(t) = 2 + \sin(\omega t)$ at angular velocity
$\omega = 1/2$ ($T = 4\pi$) initialized with zero charge $Q(0) = 0$, we prove that a purely
sinusoidal current $I(t) = \cos(2\omega t)$ yields zero net cycle supplied energy
$\int_0^{4\pi} V(t)I(t)\,dt = 0$, whereas the zero-mean multi-harmonic current profile of
Eq. (20) yields the exact closed-form cycle supplied energy
$\bigl(\frac{53515}{6} - \frac{46360}{3\sqrt{3}}\bigr)\pi < -8$ [J] (with cycle-averaged power
$\approx -0.7049$ [W] $\in (-3/4, -7/10)$) scaling linearly across $n$ cycles.

## Main declarations

- `Papers.arxiv_2210_14057.sinusoidalCap`, `Papers.arxiv_2210_14057.sinusoidalCap_def`,
  `Papers.arxiv_2210_14057.sinusoidalCap_apply`, `Papers.arxiv_2210_14057.sinusoidalCap_pos`,
  `Papers.arxiv_2210_14057.hasDerivAt_sinusoidalCap`,
  `Papers.arxiv_2210_14057.deriv_sinusoidalCap`.
- `Papers.arxiv_2210_14057.sinusoidalTestCurrent`,
  `Papers.arxiv_2210_14057.sinusoidalTestCharge`,
  `Papers.arxiv_2210_14057.integral_suppliedEnergy_sinusoidalTestCurrent`.
- `Papers.arxiv_2210_14057.harvestingCurrent`,
  `Papers.arxiv_2210_14057.harvestingCurrent_periodic`,
  `Papers.arxiv_2210_14057.integral_harvestingCurrent_zero`,
  `Papers.arxiv_2210_14057.harvestingCharge`,
  `Papers.arxiv_2210_14057.hasDerivAt_harvestingCharge`,
  `Papers.arxiv_2210_14057.integral_suppliedEnergy_harvestingCurrent_exact`,
  `Papers.arxiv_2210_14057.integral_suppliedEnergy_harvestingCurrent_lt_neg_eight`,
  `Papers.arxiv_2210_14057.cycleAveragePower_harvestingCurrent_bounds`,
  `Papers.arxiv_2210_14057.multiCycle_suppliedEnergy_harvestingCurrent`.

## Source correspondence

Corresponds to Dimitri Jeltsema, *Time-Varying Capacitors as Lossless Two-Port Devices*,
`arXiv:2210.14057v1` (`Jeltsema_TV_caps_V10.tex`, lines 185–217):
- Section 4.3 (`An apparent 'energy harvesting' device`): `\label{eq:C(t)}` (Eq. (19)), zero-energy
  balance for $I(t) = \cos(2\omega t)$, `\label{eq:I_profile}` (Eq. (20)), exact cycle supplied
  energy, cycle-averaged power, and linear multi-cycle energy gain (lines 185–217).

## Formalization Notes

In Section 4.3 (`Jeltsema_TV_caps_V10.tex`, unnumbered display equation following Eq. (20),
lines 203–206), the unnormalized one-cycle supplied energy integral $\oint_0^T V(t)I(t)\,dt$ for
$C(t) = 2 + \sin(\omega t)$ ($\omega = 1/2$, $T = 4\pi$) under the current profile of Eq. (20) is
printed as $\approx -0.7\text{ [joules]}$, whereas the exact integral evaluates to
$\bigl(\frac{53515}{6} - \frac{46360}{3\sqrt{3}}\bigr)\pi \approx -8.8577\text{ [J]}$, and
$-0.7049\text{ [W]} \approx -0.7$ is the cycle-averaged supplied power
$\frac{1}{T}\oint_0^T V(t)I(t)\,dt$. Both quantities are strictly negative, so the overunity
conclusion holds; see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2210_14057

/-! ### Section 4.3: Apparent Energy-Harvesting Cyclic Capacitor -/

/-- Sinusoidally varying rotating-plate capacitance $C(t) = 2 + \sin(\omega t)$. -/
noncomputable def sinusoidalCap (ω t : ℝ) : ℝ :=
  2 + Real.sin (ω * t)

/-- Definitional equality for `sinusoidalCap`. -/
theorem sinusoidalCap_def (ω : ℝ) : sinusoidalCap ω = fun t ↦ 2 + Real.sin (ω * t) :=
  rfl

/-- Evaluation of `sinusoidalCap`. -/
@[simp, grind =]
theorem sinusoidalCap_apply (ω t : ℝ) : sinusoidalCap ω t = 2 + Real.sin (ω * t) :=
  rfl

/-- Since $\sin(\omega t) \ge -1$, the capacitance $C(t) = 2 + \sin(\omega t)$ satisfies
$1 \le C(t)$ and hence $0 < C(t)$ everywhere. -/
theorem sinusoidalCap_pos (ω t : ℝ) : 0 < sinusoidalCap ω t := by
  rw [sinusoidalCap_apply]
  linarith [Real.neg_one_le_sin (ω * t)]

/-- Derivative of `sinusoidalCap ω` at time `t` is $\omega \cos(\omega t)$. -/
theorem hasDerivAt_sinusoidalCap (ω t : ℝ) :
    HasDerivAt (sinusoidalCap ω) (ω * Real.cos (ω * t)) t := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ ω * τ) ω t := hasDerivAt_const_mul ω
  have hsin := (Real.hasDerivAt_sin (ω * t)).comp t hlin
  refine ((hasDerivAt_const t (2 : ℝ)).fun_add hsin).congr_deriv ?_
  ring

/-- The derivative of `sinusoidalCap ω` at `t` is `ω * Real.cos (ω * t)`. -/
@[simp]
theorem deriv_sinusoidalCap (ω t : ℝ) :
    deriv (sinusoidalCap ω) t = ω * Real.cos (ω * t) :=
  (hasDerivAt_sinusoidalCap ω t).deriv

/-- Purely sinusoidal test current $I(t) = \cos(2\omega t)$. -/
noncomputable def sinusoidalTestCurrent (ω t : ℝ) : ℝ :=
  Real.cos (2 * ω * t)

/-- Definitional equality for `sinusoidalTestCurrent`. -/
theorem sinusoidalTestCurrent_def (ω : ℝ) :
    sinusoidalTestCurrent ω = fun t ↦ Real.cos (2 * ω * t) :=
  rfl

/-- Evaluation of `sinusoidalTestCurrent`. -/
@[simp, grind =]
theorem sinusoidalTestCurrent_apply (ω t : ℝ) :
    sinusoidalTestCurrent ω t = Real.cos (2 * ω * t) :=
  rfl

/-- Charge trajectory $Q(t) = \sin t$ associated with $I(t) = \cos(2\omega t)$ at $\omega = 1/2$
and $Q(0) = 0$. -/
noncomputable def sinusoidalTestCharge (t : ℝ) : ℝ :=
  Real.sin t

/-- Definitional equality for `sinusoidalTestCharge`. -/
theorem sinusoidalTestCharge_def : sinusoidalTestCharge = Real.sin :=
  rfl

/-- Evaluation of `sinusoidalTestCharge`. -/
@[simp, grind =]
theorem sinusoidalTestCharge_apply (t : ℝ) : sinusoidalTestCharge t = Real.sin t :=
  rfl

/-- Derivative of `sinusoidalTestCharge` at `t` equals `sinusoidalTestCurrent (1 / 2) t`. -/
theorem hasDerivAt_sinusoidalTestCharge (t : ℝ) :
    HasDerivAt sinusoidalTestCharge (sinusoidalTestCurrent (1 / 2) t) t := by
  have harg : (2 : ℝ) * (1 / 2) * t = t := by ring
  rw [sinusoidalTestCurrent_apply, harg]
  exact Real.hasDerivAt_sin t

private lemma sin_four_pi_eq_zero : Real.sin (4 * Real.pi) = 0 := by
  have harg : 4 * Real.pi = 0 + (2 : ℕ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_zero]

private lemma cos_four_pi_eq_one : Real.cos (4 * Real.pi) = 1 := by
  have harg : 4 * Real.pi = 0 + (2 : ℕ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_zero]

/-- For the sinusoidal capacitance $C(t) = 2 + \sin(t/2)$ ($\omega = 1/2$, period $T = 4\pi$) and
purely sinusoidal current $I(t) = \cos(t)$ starting from $Q(0) = 0$, the supplied energy over one
full cycle $[0, 4\pi]$ vanishes: $\int_0^{4\pi} V(t)I(t)\,dt = 0$. -/
theorem integral_suppliedEnergy_sinusoidalTestCurrent :
    ∫ t in (0 : ℝ)..(4 * Real.pi),
      (sinusoidalTestCharge t / sinusoidalCap (1 / 2) t) * sinusoidalTestCurrent (1 / 2) t = 0 := by
  let V : ℝ → ℝ := fun t ↦ sinusoidalTestCharge t / sinusoidalCap (1 / 2) t
  let C : ℝ → ℝ := sinusoidalCap (1 / 2)
  let Q : ℝ → ℝ := sinusoidalTestCharge
  have hC_diff : ∀ t : ℝ, HasDerivAt C (deriv C t) t := fun t ↦ by
    rw [deriv_sinusoidalCap]
    exact hasDerivAt_sinusoidalCap (1 / 2) t
  have hV_diff : ∀ t : ℝ, DifferentiableAt ℝ V t := fun t ↦
    (hasDerivAt_sinusoidalTestCharge t).differentiableAt.div
      (hC_diff t).differentiableAt (sinusoidalCap_pos (1 / 2) t).ne'
  have hcap_eq : ∀ t : ℝ, capCurrent C V t = sinusoidalTestCurrent (1 / 2) t := by
    intro t
    have hQ_eq : Q = capCharge C V := by
      ext s
      rw [capCharge_apply]
      dsimp only [Q, V, C]
      exact (mul_div_cancel₀ _ (sinusoidalCap_pos (1 / 2) s).ne').symm
    rw [← deriv_capCharge_eq_capCurrent (hC_diff t).differentiableAt (hV_diff t), ← hQ_eq]
    exact (hasDerivAt_sinusoidalTestCharge t).deriv
  have hint1 : IntervalIntegrable (fun t ↦ V t * capCurrent C V t)
      MeasureTheory.volume 0 (4 * Real.pi) := by
    have hcont : Continuous (fun t ↦ V t * capCurrent C V t) := by
      have heq : (fun t ↦ V t * capCurrent C V t) =
          fun t ↦ V t * sinusoidalTestCurrent (1 / 2) t :=
        funext fun t ↦ by rw [hcap_eq t]
      rw [heq]
      exact (Continuous.div Real.continuous_sin
        (continuous_const.add (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
        (fun t ↦ (sinusoidalCap_pos (1 / 2) t).ne')).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    exact hcont.intervalIntegrable 0 (4 * Real.pi)
  have hint2 : IntervalIntegrable (fun t ↦ (1 / 2) * deriv C t * V t ^ 2)
      MeasureTheory.volume 0 (4 * Real.pi) := by
    have hcont : Continuous (fun t ↦ (1 / 2) * deriv C t * V t ^ 2) := by
      have hdC : deriv C = fun t ↦ (1 / 2) * Real.cos ((1 / 2) * t) :=
        funext fun t ↦ deriv_sinusoidalCap (1 / 2) t
      rw [hdC]
      have hVcont : Continuous V := Continuous.div Real.continuous_sin
        (continuous_const.add (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
        (fun t ↦ (sinusoidalCap_pos (1 / 2) t).ne')
      exact (continuous_const.mul (continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).mul (hVcont.pow 2)
    exact hcont.intervalIntegrable 0 (4 * Real.pi)
  have hC_cyc : C 0 = C (4 * Real.pi) := by
    dsimp only [C]
    rw [sinusoidalCap_apply, sinusoidalCap_apply, mul_zero, Real.sin_zero]
    have harg : (1 / 2 : ℝ) * (4 * Real.pi) = 2 * Real.pi := by ring
    rw [harg, Real.sin_two_pi]
  have hV_cyc : V 0 = V (4 * Real.pi) := by
    dsimp only [V]
    rw [sinusoidalTestCharge_apply, sinusoidalTestCharge_apply, Real.sin_zero, sin_four_pi_eq_zero,
      zero_div, zero_div]
  have hheq : (fun t ↦ V t * sinusoidalTestCurrent (1 / 2) t) =
      fun t ↦ V t * capCurrent C V t := funext fun t ↦ by rw [hcap_eq t]
  rw [hheq, cyclic_supplied_energy_eq_integral_half_derivCap
    (fun t _ ↦ hC_diff t) (fun t _ ↦ (hV_diff t).hasDerivAt) hint1 hint2 hC_cyc hV_cyc]
  let g : ℝ → ℝ := fun t ↦ (1 / 2) * deriv C t * V t ^ 2
  have hg_cont : Continuous g := by
    have hdC : deriv C = fun t ↦ (1 / 2) * Real.cos ((1 / 2) * t) :=
      funext fun t ↦ deriv_sinusoidalCap (1 / 2) t
    dsimp only [g]
    rw [hdC]
    have hVcont : Continuous V := Continuous.div Real.continuous_sin
      (continuous_const.add (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
      (fun t ↦ (sinusoidalCap_pos (1 / 2) t).ne')
    exact (continuous_const.mul (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).mul (hVcont.pow 2)
  have hsplit :=
    intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hg_cont.intervalIntegrable 0 (2 * Real.pi))
      (hg_cont.intervalIntegrable (2 * Real.pi) (4 * Real.pi))
  have hint_first : ∫ t in (0 : ℝ)..(2 * Real.pi), g t = 0 := by
    have hrefl :=
      intervalIntegral.integral_comp_sub_left g (2 * Real.pi) (a := 0) (b := 2 * Real.pi)
    have hneg : ∀ t : ℝ, g (2 * Real.pi - t) = -g t := by
      intro t
      dsimp only [g, V, C]
      rw [deriv_sinusoidalCap, deriv_sinusoidalCap, sinusoidalCap_apply, sinusoidalCap_apply,
        sinusoidalTestCharge_apply, sinusoidalTestCharge_apply]
      have harg : (1 / 2 : ℝ) * (2 * Real.pi - t) = Real.pi - (1 / 2) * t := by ring
      rw [harg, Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_two_pi_sub]
      ring
    simp only [sub_self, sub_zero] at hrefl
    have hrefl' : ∫ t in (0 : ℝ)..(2 * Real.pi), g (2 * Real.pi - t) =
        -∫ t in (0 : ℝ)..(2 * Real.pi), g t := by
      simp_rw [hneg]
      exact intervalIntegral.integral_neg
    linarith
  have hint_second : ∫ t in (2 * Real.pi)..(4 * Real.pi), g t = 0 := by
    have hrefl := intervalIntegral.integral_comp_sub_left g (6 * Real.pi)
      (a := 2 * Real.pi) (b := 4 * Real.pi)
    have hneg : ∀ t : ℝ, g (6 * Real.pi - t) = -g t := by
      intro t
      dsimp only [g, V, C]
      rw [deriv_sinusoidalCap, deriv_sinusoidalCap, sinusoidalCap_apply, sinusoidalCap_apply,
        sinusoidalTestCharge_apply, sinusoidalTestCharge_apply]
      have harg1 : (1 / 2 : ℝ) * (6 * Real.pi - t) = (Real.pi - (1 / 2) * t) + 2 * Real.pi := by
        ring
      have harg2 : 6 * Real.pi - t = (2 * Real.pi - t) + (2 : ℕ) * (2 * Real.pi) := by
        push_cast
        ring
      rw [harg1, Real.sin_add_two_pi, Real.cos_add_two_pi, Real.sin_pi_sub, Real.cos_pi_sub,
        harg2, Real.sin_add_nat_mul_two_pi, Real.sin_two_pi_sub]
      ring
    have hb1 : 6 * Real.pi - 4 * Real.pi = 2 * Real.pi := by ring
    have hb2 : 6 * Real.pi - 2 * Real.pi = 4 * Real.pi := by ring
    rw [hb1, hb2] at hrefl
    have hrefl' : ∫ t in (2 * Real.pi)..(4 * Real.pi), g (6 * Real.pi - t) =
        -∫ t in (2 * Real.pi)..(4 * Real.pi), g t := by
      simp_rw [hneg]
      exact intervalIntegral.integral_neg
    linarith
  change ∫ t in (0 : ℝ)..(4 * Real.pi), g t = 0
  linarith

/-- Zero-mean multi-harmonic current profile
$I(t) = \frac{5}{2}\sin(\omega t) - \frac{1}{4}\cos(\omega t) - 5\sin(2\omega t) -
\frac{5}{4}\cos(2\omega t) + \frac{11}{4}\cos(3\omega t) - \frac{5}{4}\cos(4\omega t)$. -/
noncomputable def harvestingCurrent (ω t : ℝ) : ℝ :=
  (5 / 2) * Real.sin (ω * t) - (1 / 4) * Real.cos (ω * t) - 5 * Real.sin (2 * ω * t) -
    (5 / 4) * Real.cos (2 * ω * t) + (11 / 4) * Real.cos (3 * ω * t) -
    (5 / 4) * Real.cos (4 * ω * t)

/-- Definitional equality for `harvestingCurrent`. -/
theorem harvestingCurrent_def (ω : ℝ) :
    harvestingCurrent ω = fun t ↦
      (5 / 2) * Real.sin (ω * t) - (1 / 4) * Real.cos (ω * t) - 5 * Real.sin (2 * ω * t) -
        (5 / 4) * Real.cos (2 * ω * t) + (11 / 4) * Real.cos (3 * ω * t) -
        (5 / 4) * Real.cos (4 * ω * t) :=
  rfl

/-- Evaluation of `harvestingCurrent`. -/
@[simp, grind =]
theorem harvestingCurrent_apply (ω t : ℝ) :
    harvestingCurrent ω t =
      (5 / 2) * Real.sin (ω * t) - (1 / 4) * Real.cos (ω * t) - 5 * Real.sin (2 * ω * t) -
        (5 / 4) * Real.cos (2 * ω * t) + (11 / 4) * Real.cos (3 * ω * t) -
        (5 / 4) * Real.cos (4 * ω * t) :=
  rfl

/-- Exact charge trajectory $Q(t) = \int_0^t I(\tau)\,d\tau$ for `harvestingCurrent (1 / 2)`
starting from $Q(0) = 0$. -/
noncomputable def harvestingCharge (t : ℝ) : ℝ :=
  5 * (1 - Real.cos ((1 / 2) * t)) - (1 / 2) * Real.sin ((1 / 2) * t) - 5 * (1 - Real.cos t) -
    (5 / 4) * Real.sin t + (11 / 6) * Real.sin ((3 / 2) * t) - (5 / 8) * Real.sin (2 * t)

/-- Definitional equality for `harvestingCharge`. -/
theorem harvestingCharge_def :
    harvestingCharge = fun t ↦
      5 * (1 - Real.cos ((1 / 2) * t)) - (1 / 2) * Real.sin ((1 / 2) * t) - 5 * (1 - Real.cos t) -
        (5 / 4) * Real.sin t + (11 / 6) * Real.sin ((3 / 2) * t) - (5 / 8) * Real.sin (2 * t) :=
  rfl

/-- Evaluation of `harvestingCharge`. -/
@[simp, grind =]
theorem harvestingCharge_apply (t : ℝ) :
    harvestingCharge t =
      5 * (1 - Real.cos ((1 / 2) * t)) - (1 / 2) * Real.sin ((1 / 2) * t) - 5 * (1 - Real.cos t) -
        (5 / 4) * Real.sin t + (11 / 6) * Real.sin ((3 / 2) * t) - (5 / 8) * Real.sin (2 * t) :=
  rfl

/-- At $t = 0$, `harvestingCharge 0 = 0`. -/
theorem harvestingCharge_zero : harvestingCharge 0 = 0 := by
  rw [harvestingCharge_apply]
  simp

/-- After one full cycle $T = 4\pi$, the charge returns to zero:
`harvestingCharge (4 * Real.pi) = 0`. -/
theorem harvestingCharge_four_pi : harvestingCharge (4 * Real.pi) = 0 := by
  rw [harvestingCharge_apply]
  have h1 : (1 / 2 : ℝ) * (4 * Real.pi) = 2 * Real.pi := by ring
  have h2 : (3 / 2 : ℝ) * (4 * Real.pi) = 0 + (3 : ℕ) * (2 * Real.pi) := by
    push_cast
    ring
  have h3 : 2 * (4 * Real.pi) = 0 + (4 : ℕ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [h1, h2, h3, Real.cos_two_pi, Real.sin_two_pi, cos_four_pi_eq_one, sin_four_pi_eq_zero,
    Real.sin_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi, Real.sin_zero]
  ring

/-- `harvestingCharge` is $4\pi$-periodic:
`harvestingCharge (t + 4 * Real.pi) = harvestingCharge t`. -/
theorem harvestingCharge_periodic (t : ℝ) :
    harvestingCharge (t + 4 * Real.pi) = harvestingCharge t := by
  rw [harvestingCharge_apply, harvestingCharge_apply]
  have hc1 : Real.cos ((1 / 2) * (t + 4 * Real.pi)) = Real.cos ((1 / 2) * t) := by
    have harg : (1 / 2 : ℝ) * (t + 4 * Real.pi) = (1 / 2) * t + 2 * Real.pi := by ring
    rw [harg, Real.cos_add_two_pi]
  have hs1 : Real.sin ((1 / 2) * (t + 4 * Real.pi)) = Real.sin ((1 / 2) * t) := by
    have harg : (1 / 2 : ℝ) * (t + 4 * Real.pi) = (1 / 2) * t + 2 * Real.pi := by ring
    rw [harg, Real.sin_add_two_pi]
  have hc2 : Real.cos (t + 4 * Real.pi) = Real.cos t := by
    have harg : t + 4 * Real.pi = t + (2 : ℕ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [harg, Real.cos_add_nat_mul_two_pi]
  have hs2 : Real.sin (t + 4 * Real.pi) = Real.sin t := by
    have harg : t + 4 * Real.pi = t + (2 : ℕ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [harg, Real.sin_add_nat_mul_two_pi]
  have hs3 : Real.sin ((3 / 2) * (t + 4 * Real.pi)) = Real.sin ((3 / 2) * t) := by
    have harg : (3 / 2 : ℝ) * (t + 4 * Real.pi) = (3 / 2) * t + (3 : ℕ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [harg, Real.sin_add_nat_mul_two_pi]
  have hs4 : Real.sin (2 * (t + 4 * Real.pi)) = Real.sin (2 * t) := by
    have harg : 2 * (t + 4 * Real.pi) = 2 * t + (4 : ℕ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [harg, Real.sin_add_nat_mul_two_pi]
  rw [hc1, hs1, hc2, hs2, hs3, hs4]

/-- `harvestingCurrent (1 / 2)` is $4\pi$-periodic:
`harvestingCurrent (1 / 2) (t + 4 * Real.pi) = harvestingCurrent (1 / 2) t`. -/
theorem harvestingCurrent_periodic (t : ℝ) :
    harvestingCurrent (1 / 2) (t + 4 * Real.pi) = harvestingCurrent (1 / 2) t := by
  simp only [harvestingCurrent_apply]
  have ha1 : (1 / 2 : ℝ) * (t + 4 * Real.pi) = (1 / 2) * t + 2 * Real.pi := by ring
  have ha2 : 2 * (1 / 2 : ℝ) * (t + 4 * Real.pi) =
      2 * (1 / 2) * t + (2 : ℕ) * (2 * Real.pi) := by
    push_cast
    ring
  have ha3 : 3 * (1 / 2 : ℝ) * (t + 4 * Real.pi) =
      3 * (1 / 2) * t + (3 : ℕ) * (2 * Real.pi) := by
    push_cast
    ring
  have ha4 : 4 * (1 / 2 : ℝ) * (t + 4 * Real.pi) =
      4 * (1 / 2) * t + (4 : ℕ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [ha1, ha2, ha3, ha4, Real.sin_add_two_pi, Real.cos_add_two_pi,
    Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi,
    Real.cos_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi]

/-- Differentiating `harvestingCharge` yields `harvestingCurrent (1 / 2)` at every time `t`. -/
theorem hasDerivAt_harvestingCharge (t : ℝ) :
    HasDerivAt harvestingCharge (harvestingCurrent (1 / 2) t) t := by
  have hd1 : HasDerivAt (fun τ : ℝ ↦ 5 * (1 - Real.cos ((1 / 2) * τ)))
      ((5 / 2) * Real.sin ((1 / 2) * t)) t := by
    have hcos := (Real.hasDerivAt_cos ((1 / 2) * t)).comp t (hasDerivAt_const_mul (1 / 2 : ℝ))
    refine (((hasDerivAt_const t (1 : ℝ)).sub hcos).const_mul 5).congr_deriv ?_
    ring
  have hd2 : HasDerivAt (fun τ : ℝ ↦ (1 / 2) * Real.sin ((1 / 2) * τ))
      ((1 / 4) * Real.cos ((1 / 2) * t)) t := by
    have hsin := (Real.hasDerivAt_sin ((1 / 2) * t)).comp t (hasDerivAt_const_mul (1 / 2 : ℝ))
    refine (hsin.const_mul (1 / 2 : ℝ)).congr_deriv ?_
    ring
  have hd3 : HasDerivAt (fun τ : ℝ ↦ 5 * (1 - Real.cos τ)) (5 * Real.sin t) t := by
    refine (((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)).const_mul 5).congr_deriv ?_
    ring
  have hd4 : HasDerivAt (fun τ : ℝ ↦ (5 / 4) * Real.sin τ) ((5 / 4) * Real.cos t) t := by
    refine ((Real.hasDerivAt_sin t).const_mul (5 / 4 : ℝ)).congr_deriv ?_
    ring
  have hd5 : HasDerivAt (fun τ : ℝ ↦ (11 / 6) * Real.sin ((3 / 2) * τ))
      ((11 / 4) * Real.cos ((3 / 2) * t)) t := by
    have hsin := (Real.hasDerivAt_sin ((3 / 2) * t)).comp t (hasDerivAt_const_mul (3 / 2 : ℝ))
    refine (hsin.const_mul (11 / 6 : ℝ)).congr_deriv ?_
    ring
  have hd6 : HasDerivAt (fun τ : ℝ ↦ (5 / 8) * Real.sin (2 * τ))
      ((5 / 4) * Real.cos (2 * t)) t := by
    have hsin := (Real.hasDerivAt_sin (2 * t)).comp t (hasDerivAt_const_mul (2 : ℝ))
    refine (hsin.const_mul (5 / 8 : ℝ)).congr_deriv ?_
    ring
  rw [harvestingCharge_def, harvestingCurrent_apply]
  refine (((((hd1.sub hd2).sub hd3).sub hd4).add hd5).sub hd6).congr_deriv ?_
  have ha2 : (2 : ℝ) * (1 / 2) * t = t := by ring
  have ha3 : (3 : ℝ) * (1 / 2) * t = (3 / 2) * t := by ring
  have ha4 : (4 : ℝ) * (1 / 2) * t = 2 * t := by ring
  rw [ha2, ha3, ha4]

/-- `harvestingCurrent (1 / 2)` has zero mean over one period $T = 4\pi$:
$\int_0^{4\pi} I(t)\,dt = 0$. -/
theorem integral_harvestingCurrent_zero :
    ∫ t in (0 : ℝ)..(4 * Real.pi), harvestingCurrent (1 / 2) t = 0 := by
  have hint : IntervalIntegrable (harvestingCurrent (1 / 2)) MeasureTheory.volume 0 (4 * Real.pi)
    := by
    have hcont : Continuous (harvestingCurrent (1 / 2)) := by
      rw [harvestingCurrent_def]
      fun_prop
    exact hcont.intervalIntegrable 0 (4 * Real.pi)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_harvestingCharge t) hint,
    harvestingCharge_four_pi, harvestingCharge_zero, sub_self]

private noncomputable def qReduced (u : ℝ) : ℝ :=
  5 * (1 - Real.cos u) - (1 / 2) * Real.sin u - 5 * (1 - Real.cos (2 * u)) -
    (5 / 4) * Real.sin (2 * u) + (11 / 6) * Real.sin (3 * u) - (5 / 8) * Real.sin (4 * u)

private lemma harvestingCharge_two_mul (u : ℝ) : harvestingCharge (2 * u) = qReduced u := by
  rw [harvestingCharge_apply, qReduced]
  have h1 : (1 / 2 : ℝ) * (2 * u) = u := by ring
  have h2 : (3 / 2 : ℝ) * (2 * u) = 3 * u := by ring
  have h3 : 2 * (2 * u) = 4 * u := by ring
  rw [h1, h2, h3]

private noncomputable def qSqEvenPoly (s : ℝ) : ℝ :=
  50 + 100 * s - 75 * s ^ 2 - (820 / 3) * s ^ 3 - (145 / 3) * s ^ 4 +
    (590 / 3) * s ^ 5 + (1159 / 9) * s ^ 6 - 25 * s ^ 8

private noncomputable def qSqOddPoly (s : ℝ) : ℝ :=
  -50 - 100 * s + 50 * s ^ 2 + (670 / 3) * s ^ 3 + (370 / 3) * s ^ 4 -
    100 * s ^ 5 - (220 / 3) * s ^ 6

private noncomputable def qQuotPoly (s : ℝ) : ℝ :=
  23860 / 3 - (10910 / 3) * s + (5020 / 3) * s ^ 2 - (2050 / 3) * s ^ 3 +
    (850 / 3) * s ^ 4 - (580 / 3) * s ^ 5 + (220 / 3) * s ^ 6

private lemma qReduced_sq_decomp (u : ℝ) :
    (qReduced u) ^ 2 = qSqEvenPoly (Real.sin u) + Real.cos u * qSqOddPoly (Real.sin u) := by
  let s : ℝ := Real.sin u
  let c : ℝ := Real.cos u
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq u
  have hs2 : Real.sin (2 * u) = 2 * s * c := Real.sin_two_mul u
  have hc2 : Real.cos (2 * u) = 1 - 2 * s ^ 2 := by
    rw [Real.cos_two_mul]
    have hcc : c ^ 2 = 1 - s ^ 2 := by linear_combination hsc
    dsimp only [c] at hcc
    rw [hcc]
    ring
  have hs3 : Real.sin (3 * u) = 3 * s - 4 * s ^ 3 := Real.sin_three_mul u
  have hs4 : Real.sin (4 * u) = 4 * s * c * (1 - 2 * s ^ 2) := by
    have h4 : 4 * u = 2 * (2 * u) := by ring
    rw [h4, Real.sin_two_mul, hs2, hc2]
    ring
  have hq : qReduced u =
      (5 - (1 / 2) * s - 10 * s ^ 2 + (11 / 2) * s - (22 / 3) * s ^ 3) +
        c * (-5 - (5 / 2) * s - (5 / 2) * s + 5 * s ^ 3) := by
    dsimp only [qReduced]
    rw [hs2, hc2, hs3, hs4]
    dsimp only [s, c]
    ring
  rw [hq]
  dsimp only [qSqEvenPoly, qSqOddPoly]
  have hc2' : c ^ 2 = 1 - s ^ 2 := by linear_combination hsc
  calc
    ((5 - (1 / 2) * s - 10 * s ^ 2 + (11 / 2) * s - (22 / 3) * s ^ 3) +
        c * (-5 - (5 / 2) * s - (5 / 2) * s + 5 * s ^ 3)) ^ 2
      = (5 - (1 / 2) * s - 10 * s ^ 2 + (11 / 2) * s - (22 / 3) * s ^ 3) ^ 2 +
          c ^ 2 * (-5 - (5 / 2) * s - (5 / 2) * s + 5 * s ^ 3) ^ 2 +
          c * (2 * (5 - (1 / 2) * s - 10 * s ^ 2 + (11 / 2) * s - (22 / 3) * s ^ 3) *
            (-5 - (5 / 2) * s - (5 / 2) * s + 5 * s ^ 3)) := by ring
    _ = (5 - (1 / 2) * s - 10 * s ^ 2 + (11 / 2) * s - (22 / 3) * s ^ 3) ^ 2 +
          (1 - s ^ 2) * (-5 - (5 / 2) * s - (5 / 2) * s + 5 * s ^ 3) ^ 2 +
          c * (2 * (5 - (1 / 2) * s - 10 * s ^ 2 + (11 / 2) * s - (22 / 3) * s ^ 3) *
            (-5 - (5 / 2) * s - (5 / 2) * s + 5 * s ^ 3)) := by rw [hc2']
    _ = (50 + 100 * s - 75 * s ^ 2 - (820 / 3) * s ^ 3 - (145 / 3) * s ^ 4 +
          (590 / 3) * s ^ 5 + (1159 / 9) * s ^ 6 - 25 * s ^ 8) +
          c * (-50 - 100 * s + 50 * s ^ 2 + (670 / 3) * s ^ 3 + (370 / 3) * s ^ 4 -
            100 * s ^ 5 - (220 / 3) * s ^ 6) := by ring

private lemma poly_div_identity (s : ℝ) :
    (1 / 2) * qSqOddPoly s * (1 - s ^ 2) =
      (1 / 2) * qQuotPoly s * (s + 2) ^ 2 - (26050 / 3) * (s + 2) + 1435 := by
  dsimp only [qSqOddPoly, qQuotPoly]
  ring

private lemma integral_even_part_zero :
    ∫ u in (0 : ℝ)..(2 * Real.pi),
      (1 / 2) * Real.cos u * (qSqEvenPoly (Real.sin u) / (2 + Real.sin u) ^ 2) = 0 := by
  let f : ℝ → ℝ := fun s ↦ (1 / 2) * (qSqEvenPoly s / (max 1 (2 + s)) ^ 2)
  have hf_cont : Continuous f := by
    have hden : ∀ s : ℝ, (max 1 (2 + s)) ^ 2 ≠ 0 := fun s ↦ by
      have h1 : (0 : ℝ) < max 1 (2 + s) := lt_of_lt_of_le zero_lt_one (le_max_left 1 (2 + s))
      exact pow_ne_zero 2 h1.ne'
    dsimp only [f, qSqEvenPoly]
    fun_prop (disch := assumption)
  let F : ℝ → ℝ := fun s ↦ ∫ x in (0 : ℝ)..s, f x
  have hF_deriv : ∀ u : ℝ,
      HasDerivAt (fun τ ↦ F (Real.sin τ))
        ((1 / 2) * Real.cos u * (qSqEvenPoly (Real.sin u) / (2 + Real.sin u) ^ 2)) u := by
    intro u
    have hcomp := (hf_cont.integral_hasStrictDerivAt 0 (Real.sin u)).hasDerivAt.comp u
      (Real.hasDerivAt_sin u)
    refine hcomp.congr_deriv ?_
    dsimp only [f]
    have hmax : max 1 (2 + Real.sin u) = 2 + Real.sin u :=
      max_eq_right (by linarith [Real.neg_one_le_sin u])
    rw [hmax]
    ring
  have hint : IntervalIntegrable
      (fun u ↦ (1 / 2) * Real.cos u * (qSqEvenPoly (Real.sin u) / (2 + Real.sin u) ^ 2))
      MeasureTheory.volume 0 (2 * Real.pi) := by
    have hden : ∀ u : ℝ, (2 + Real.sin u) ^ 2 ≠ 0 := fun u ↦
      pow_ne_zero 2 (by linarith [Real.neg_one_le_sin u])
    have hcont : Continuous
        (fun u ↦ (1 / 2) * Real.cos u * (qSqEvenPoly (Real.sin u) / (2 + Real.sin u) ^ 2)) := by
      dsimp only [qSqEvenPoly]
      fun_prop (disch := assumption)
    exact hcont.intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hF_deriv u) hint,
    Real.sin_two_pi, Real.sin_zero, sub_self]

private lemma integral_sin_pow_two_pi :
    (∫ u in (0 : ℝ)..(2 * Real.pi), (Real.sin u) ^ 0) = 2 * Real.pi ∧
    (∫ u in (0 : ℝ)..(2 * Real.pi), (Real.sin u) ^ 1) = 0 ∧
    (∫ u in (0 : ℝ)..(2 * Real.pi), (Real.sin u) ^ 2) = Real.pi ∧
    (∫ u in (0 : ℝ)..(2 * Real.pi), (Real.sin u) ^ 3) = 0 ∧
    (∫ u in (0 : ℝ)..(2 * Real.pi), (Real.sin u) ^ 4) = (3 / 4) * Real.pi ∧
    (∫ u in (0 : ℝ)..(2 * Real.pi), (Real.sin u) ^ 5) = 0 ∧
    (∫ u in (0 : ℝ)..(2 * Real.pi), (Real.sin u) ^ 6) = (5 / 8) * Real.pi := by
  have h0 : (∫ u in (0 : ℝ)..(2 * Real.pi), (Real.sin u) ^ 0) = 2 * Real.pi := by
    simp
  have h1 : (∫ u in (0 : ℝ)..(2 * Real.pi), (Real.sin u) ^ 1) = 0 := by
    simp [integral_sin]
  have hstep : ∀ n : ℕ,
      (∫ u in (0 : ℝ)..(2 * Real.pi), Real.sin u ^ (n + 2)) =
        ((n : ℝ) + 1) / ((n : ℝ) + 2) * ∫ u in (0 : ℝ)..(2 * Real.pi), Real.sin u ^ n := by
    intro n
    rw [integral_sin_pow]
    simp
  have h2 : (∫ u in (0 : ℝ)..(2 * Real.pi), Real.sin u ^ 2) = Real.pi := by
    have hs := hstep 0
    rw [h0] at hs
    linarith
  have h3 : (∫ u in (0 : ℝ)..(2 * Real.pi), Real.sin u ^ 3) = 0 := by
    have hs := hstep 1
    rw [h1] at hs
    linarith
  have h4 : (∫ u in (0 : ℝ)..(2 * Real.pi), Real.sin u ^ 4) = (3 / 4) * Real.pi := by
    have hs := hstep 2
    rw [h2] at hs
    linarith
  have h5 : (∫ u in (0 : ℝ)..(2 * Real.pi), Real.sin u ^ 5) = 0 := by
    have hs := hstep 3
    rw [h3] at hs
    linarith
  have h6 : (∫ u in (0 : ℝ)..(2 * Real.pi), Real.sin u ^ 6) = (5 / 8) * Real.pi := by
    have hs := hstep 4
    rw [h4] at hs
    linarith
  exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

private lemma integral_half_qQuotPoly :
    ∫ u in (0 : ℝ)..(2 * Real.pi), (1 / 2) * qQuotPoly (Real.sin u) = (53515 / 6) * Real.pi := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := integral_sin_pow_two_pi
  have hint : ∀ k : ℕ, IntervalIntegrable (fun u : ℝ ↦ Real.sin u ^ k)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    fun k ↦ (Real.continuous_sin.pow k).intervalIntegrable 0 (2 * Real.pi)
  let t0 : ℝ → ℝ := fun u ↦ (11930 / 3) * Real.sin u ^ 0
  let t1 : ℝ → ℝ := fun u ↦ -(5455 / 3) * Real.sin u ^ 1
  let t2 : ℝ → ℝ := fun u ↦ (2510 / 3) * Real.sin u ^ 2
  let t3 : ℝ → ℝ := fun u ↦ -(1025 / 3) * Real.sin u ^ 3
  let t4 : ℝ → ℝ := fun u ↦ (425 / 3) * Real.sin u ^ 4
  let t5 : ℝ → ℝ := fun u ↦ -(290 / 3) * Real.sin u ^ 5
  let t6 : ℝ → ℝ := fun u ↦ (110 / 3) * Real.sin u ^ 6
  have hexp :
      (fun u : ℝ ↦ (1 / 2) * qQuotPoly (Real.sin u)) =
      fun u : ℝ ↦ t0 u + t1 u + t2 u + t3 u + t4 u + t5 u + t6 u := by
    ext u
    dsimp only [qQuotPoly, t0, t1, t2, t3, t4, t5, t6]
    ring
  have i0 : IntervalIntegrable t0 MeasureTheory.volume 0 (2 * Real.pi) := (hint 0).const_mul _
  have i1 : IntervalIntegrable t1 MeasureTheory.volume 0 (2 * Real.pi) := (hint 1).const_mul _
  have i2 : IntervalIntegrable t2 MeasureTheory.volume 0 (2 * Real.pi) := (hint 2).const_mul _
  have i3 : IntervalIntegrable t3 MeasureTheory.volume 0 (2 * Real.pi) := (hint 3).const_mul _
  have i4 : IntervalIntegrable t4 MeasureTheory.volume 0 (2 * Real.pi) := (hint 4).const_mul _
  have i5 : IntervalIntegrable t5 MeasureTheory.volume 0 (2 * Real.pi) := (hint 5).const_mul _
  have i6 : IntervalIntegrable t6 MeasureTheory.volume 0 (2 * Real.pi) := (hint 6).const_mul _
  rw [hexp,
    intervalIntegral.integral_add (((((i0.add i1).add i2).add i3).add i4).add i5) i6,
    intervalIntegral.integral_add ((((i0.add i1).add i2).add i3).add i4) i5,
    intervalIntegral.integral_add (((i0.add i1).add i2).add i3) i4,
    intervalIntegral.integral_add ((i0.add i1).add i2) i3,
    intervalIntegral.integral_add (i0.add i1) i2,
    intervalIntegral.integral_add i0 i1]
  dsimp only [t0, t1, t2, t3, t4, t5, t6]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, h0, h1, h2, h3, h4, h5, h6]
  ring

private noncomputable def weierstrassAtan (u : ℝ) : ℝ :=
  Real.arctan ((2 * Real.tan (u / 2) + 1) / Real.sqrt 3)

private lemma hasDerivAt_weierstrassAtan {u : ℝ} (hcos : Real.cos (u / 2) ≠ 0) :
    HasDerivAt weierstrassAtan ((Real.sqrt 3 / 2) / (2 + Real.sin u)) u := by
  have hhalf : HasDerivAt (fun τ : ℝ ↦ τ / 2) (1 / 2) u := (hasDerivAt_id' u).div_const 2
  have htan : HasDerivAt (fun τ : ℝ ↦ Real.tan (τ / 2)) ((1 / 2) / Real.cos (u / 2) ^ 2) u := by
    have ht := (Real.hasDerivAt_tan hcos).comp u hhalf
    refine ht.congr_deriv ?_
    ring
  have harg : HasDerivAt (fun τ : ℝ ↦ (2 * Real.tan (τ / 2) + 1) / Real.sqrt 3)
      ((1 / Real.sqrt 3) / Real.cos (u / 2) ^ 2) u := by
    refine (((htan.const_mul 2).add_const 1).div_const (Real.sqrt 3)).congr_deriv ?_
    ring
  have hatan := (Real.hasDerivAt_arctan ((2 * Real.tan (u / 2) + 1) / Real.sqrt 3)).comp u harg
  refine hatan.congr_deriv ?_
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have htan_eq : Real.tan (u / 2) = Real.sin (u / 2) / Real.cos (u / 2) := Real.tan_eq_sin_div_cos _
  have hsin_u : Real.sin u = 2 * Real.sin (u / 2) * Real.cos (u / 2) := by
    have h2 : u = 2 * (u / 2) := by ring
    conv_lhs => rw [h2, Real.sin_two_mul]
  have hsc : Real.sin (u / 2) ^ 2 + Real.cos (u / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (u / 2)
  have hcap_pos : 2 + Real.sin u ≠ 0 := by linarith [Real.neg_one_le_sin u]
  rw [htan_eq]
  field_simp [hs3, hcos, hcap_pos]
  rw [hsq3, hsin_u]
  linear_combination -4 * hsc

private lemma tendsto_weierstrassAtan_right :
    Filter.Tendsto weierstrassAtan (nhdsWithin Real.pi (Set.Iio Real.pi))
      (nhds (Real.pi / 2)) := by
  have hhalf : Filter.Tendsto (fun u : ℝ ↦ u / 2) (nhdsWithin Real.pi (Set.Iio Real.pi))
      (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun u : ℝ ↦ u / 2) := continuous_id.div_const 2
      have hlim0 : Filter.Tendsto (fun u : ℝ ↦ u / 2) (nhds Real.pi) (nhds (Real.pi / 2)) :=
        hcont.continuousAt.tendsto
      exact hlim0.mono_left (nhdsWithin_le_nhds (s := Set.Iio Real.pi))
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact div_lt_div_of_pos_right hu two_pos
  have htan : Filter.Tendsto (fun u : ℝ ↦ Real.tan (u / 2))
      (nhdsWithin Real.pi (Set.Iio Real.pi)) Filter.atTop :=
    Real.tendsto_tan_pi_div_two.comp hhalf
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have harg : Filter.Tendsto (fun u : ℝ ↦ (2 * Real.tan (u / 2) + 1) / Real.sqrt 3)
      (nhdsWithin Real.pi (Set.Iio Real.pi)) Filter.atTop := by
    refine Filter.Tendsto.atTop_div_const hs3_pos ?_
    exact Filter.Tendsto.atTop_add (Filter.Tendsto.const_mul_atTop two_pos htan) tendsto_const_nhds
  exact (Real.tendsto_arctan_atTop.comp harg).mono_right nhdsWithin_le_nhds

private lemma tendsto_weierstrassAtan_left :
    Filter.Tendsto weierstrassAtan (nhdsWithin (-Real.pi) (Set.Ioi (-Real.pi)))
      (nhds (-(Real.pi / 2))) := by
  have hhalf : Filter.Tendsto (fun u : ℝ ↦ u / 2) (nhdsWithin (-Real.pi) (Set.Ioi (-Real.pi)))
      (nhdsWithin (-(Real.pi / 2)) (Set.Ioi (-(Real.pi / 2)))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun u : ℝ ↦ u / 2) := continuous_id.div_const 2
      have hlim0 : Filter.Tendsto (fun u : ℝ ↦ u / 2)
          (nhds (-Real.pi)) (nhds (-(Real.pi / 2))) := by
        convert hcont.continuousAt.tendsto using 2
        ring
      exact hlim0.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (-Real.pi)))
    · filter_upwards [self_mem_nhdsWithin] with u hu
      rw [Set.mem_Ioi] at hu ⊢
      linarith
  have htan : Filter.Tendsto (fun u : ℝ ↦ Real.tan (u / 2))
      (nhdsWithin (-Real.pi) (Set.Ioi (-Real.pi))) Filter.atBot :=
    Real.tendsto_tan_neg_pi_div_two.comp hhalf
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have harg : Filter.Tendsto (fun u : ℝ ↦ (2 * Real.tan (u / 2) + 1) / Real.sqrt 3)
      (nhdsWithin (-Real.pi) (Set.Ioi (-Real.pi))) Filter.atBot := by
    refine Filter.Tendsto.atBot_div_const hs3_pos ?_
    exact Filter.Tendsto.atBot_add (Filter.Tendsto.const_mul_atBot two_pos htan) tendsto_const_nhds
  exact (Real.tendsto_arctan_atBot.comp harg).mono_right nhdsWithin_le_nhds

private lemma integral_inv_two_add_sin :
    ∫ u in (0 : ℝ)..(2 * Real.pi), (1 / (2 + Real.sin u)) = 2 * Real.pi / Real.sqrt 3 := by
  let g : ℝ → ℝ := fun u ↦ 1 / (2 + Real.sin u)
  have hg_cont : Continuous g := by
    have hden : ∀ u : ℝ, 2 + Real.sin u ≠ 0 := fun u ↦ by linarith [Real.neg_one_le_sin u]
    dsimp only [g]
    fun_prop (disch := assumption)
  have hper : ∫ u in (0 : ℝ)..(2 * Real.pi), g u = ∫ u in (-Real.pi)..Real.pi, g u := by
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hg_cont.intervalIntegrable 0 Real.pi) (hg_cont.intervalIntegrable Real.pi (2 * Real.pi))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hg_cont.intervalIntegrable (-Real.pi) 0) (hg_cont.intervalIntegrable 0 Real.pi)
    have hshift : ∫ u in Real.pi..(2 * Real.pi), g u = ∫ u in (-Real.pi)..0, g u := by
      have hcomp : ∫ u in (-Real.pi)..0, g (u + 2 * Real.pi) =
          ∫ u in (-Real.pi + 2 * Real.pi)..(0 + 2 * Real.pi), g u :=
        intervalIntegral.integral_comp_add_right g (2 * Real.pi)
      have heq : (fun u : ℝ ↦ g (u + 2 * Real.pi)) = g := by
        ext u
        simp [g, Real.sin_add_two_pi]
      rw [heq, neg_add_eq_sub, show 2 * Real.pi - Real.pi = Real.pi by ring, zero_add] at hcomp
      exact hcomp.symm
    linarith
  rw [hper]
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hderiv : ∀ u ∈ Set.Ioo (-Real.pi) Real.pi,
      HasDerivAt (fun τ ↦ (2 / Real.sqrt 3) * weierstrassAtan τ) (g u) u := by
    intro u hu
    have hcos : Real.cos (u / 2) ≠ 0 := by
      refine (Real.cos_pos_of_mem_Ioo ?_).ne'
      constructor <;> linarith [hu.1, hu.2]
    refine ((hasDerivAt_weierstrassAtan hcos).const_mul (2 / Real.sqrt 3)).congr_deriv ?_
    dsimp only [g]
    field_simp [hs3]
  have hlt : -Real.pi < Real.pi := by linarith [Real.pi_pos]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hlt hderiv
    (hg_cont.intervalIntegrable (-Real.pi) Real.pi)
    (tendsto_weierstrassAtan_left.const_mul (2 / Real.sqrt 3))
    (tendsto_weierstrassAtan_right.const_mul (2 / Real.sqrt 3))]
  field_simp [hs3]
  ring

private lemma integral_inv_two_add_sin_sq :
    ∫ u in (0 : ℝ)..(2 * Real.pi), (1 / (2 + Real.sin u) ^ 2) =
      4 * Real.pi / (3 * Real.sqrt 3) := by
  let g2 : ℝ → ℝ := fun u ↦ 1 / (2 + Real.sin u) ^ 2
  have hg2_cont : Continuous g2 := by
    have hden : ∀ u : ℝ, (2 + Real.sin u) ^ 2 ≠ 0 := fun u ↦
      pow_ne_zero 2 (by linarith [Real.neg_one_le_sin u])
    dsimp only [g2]
    fun_prop (disch := assumption)
  have hper : ∫ u in (0 : ℝ)..(2 * Real.pi), g2 u = ∫ u in (-Real.pi)..Real.pi, g2 u := by
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hg2_cont.intervalIntegrable 0 Real.pi) (hg2_cont.intervalIntegrable Real.pi (2 * Real.pi))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hg2_cont.intervalIntegrable (-Real.pi) 0) (hg2_cont.intervalIntegrable 0 Real.pi)
    have hshift : ∫ u in Real.pi..(2 * Real.pi), g2 u = ∫ u in (-Real.pi)..0, g2 u := by
      have hcomp : ∫ u in (-Real.pi)..0, g2 (u + 2 * Real.pi) =
          ∫ u in (-Real.pi + 2 * Real.pi)..(0 + 2 * Real.pi), g2 u :=
        intervalIntegral.integral_comp_add_right g2 (2 * Real.pi)
      have heq : (fun u : ℝ ↦ g2 (u + 2 * Real.pi)) = g2 := by
        ext u
        simp [g2, Real.sin_add_two_pi]
      rw [heq, neg_add_eq_sub, show 2 * Real.pi - Real.pi = Real.pi by ring, zero_add] at hcomp
      exact hcomp.symm
    linarith
  rw [hper]
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  let G₂ : ℝ → ℝ := fun u ↦
    Real.cos u / (3 * (2 + Real.sin u)) + (4 / (3 * Real.sqrt 3)) * weierstrassAtan u
  have hderiv : ∀ u ∈ Set.Ioo (-Real.pi) Real.pi, HasDerivAt G₂ (g2 u) u := by
    intro u hu
    have hcos : Real.cos (u / 2) ≠ 0 := by
      refine (Real.cos_pos_of_mem_Ioo ?_).ne'
      constructor <;> linarith [hu.1, hu.2]
    have hden_ne : 3 * (2 + Real.sin u) ≠ 0 := by
      have hpos : 0 < 2 + Real.sin u := by linarith [Real.neg_one_le_sin u]
      positivity
    have hterm1 : HasDerivAt (fun τ : ℝ ↦ Real.cos τ / (3 * (2 + Real.sin τ)))
        ((-Real.sin u * (3 * (2 + Real.sin u)) - Real.cos u * (3 * Real.cos u)) /
          (3 * (2 + Real.sin u)) ^ 2) u := by
      have hden_d : HasDerivAt (fun τ : ℝ ↦ 3 * (2 + Real.sin τ)) (3 * Real.cos u) u := by
        simpa using ((hasDerivAt_const u (2 : ℝ)).fun_add (Real.hasDerivAt_sin u)).const_mul (3 : ℝ)
      exact (Real.hasDerivAt_cos u).div hden_d hden_ne
    have hterm2 := (hasDerivAt_weierstrassAtan hcos).const_mul (4 / (3 * Real.sqrt 3))
    refine (hterm1.fun_add hterm2).congr_deriv ?_
    dsimp only [g2]
    have hcap_ne : 2 + Real.sin u ≠ 0 := by linarith [Real.neg_one_le_sin u]
    have hsc : Real.sin u ^ 2 + Real.cos u ^ 2 = 1 := Real.sin_sq_add_cos_sq u
    field_simp [hs3, hcap_ne]
    linear_combination -2 * hsc
  have hlt : -Real.pi < Real.pi := by linarith [Real.pi_pos]
  have hlim_left : Filter.Tendsto G₂ (nhdsWithin (-Real.pi) (Set.Ioi (-Real.pi)))
      (nhds (Real.cos (-Real.pi) / (3 * (2 + Real.sin (-Real.pi))) +
        (4 / (3 * Real.sqrt 3)) * (-(Real.pi / 2)))) := by
    have hcont1 : ContinuousAt (fun u : ℝ ↦ Real.cos u / (3 * (2 + Real.sin u))) (-Real.pi) := by
      have hden : 3 * (2 + Real.sin (-Real.pi)) ≠ 0 := by
        simp [Real.sin_neg, Real.sin_pi]
      fun_prop (disch := assumption)
    exact (hcont1.tendsto.mono_left nhdsWithin_le_nhds).add
      (tendsto_weierstrassAtan_left.const_mul (4 / (3 * Real.sqrt 3)))
  have hlim_right : Filter.Tendsto G₂ (nhdsWithin Real.pi (Set.Iio Real.pi))
      (nhds (Real.cos Real.pi / (3 * (2 + Real.sin Real.pi)) +
        (4 / (3 * Real.sqrt 3)) * (Real.pi / 2))) := by
    have hcont1 : ContinuousAt (fun u : ℝ ↦ Real.cos u / (3 * (2 + Real.sin u))) Real.pi := by
      have hden : 3 * (2 + Real.sin Real.pi) ≠ 0 := by
        simp [Real.sin_pi]
      fun_prop (disch := assumption)
    exact (hcont1.tendsto.mono_left nhdsWithin_le_nhds).add
      (tendsto_weierstrassAtan_right.const_mul (4 / (3 * Real.sqrt 3)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hlt hderiv
    (hg2_cont.intervalIntegrable (-Real.pi) Real.pi) hlim_left hlim_right]
  simp only [Real.cos_neg, Real.sin_neg, Real.cos_pi, Real.sin_pi]
  field_simp [hs3]
  ring

/-- Exact one-cycle supplied energy for the rotating-plate capacitor $C(t) = 2 + \sin(t/2)$
($\omega = 1/2$, period $T = 4\pi$) driven by the multi-harmonic current profile `harvestingCurrent`
from $Q(0) = 0$:
$\int_0^{4\pi} V(t)I(t)\,dt = \bigl(\frac{53515}{6} - \frac{46360}{3\sqrt{3}}\bigr)\pi$. -/
theorem integral_suppliedEnergy_harvestingCurrent_exact :
    ∫ t in (0 : ℝ)..(4 * Real.pi),
      (harvestingCharge t / sinusoidalCap (1 / 2) t) * harvestingCurrent (1 / 2) t =
      (53515 / 6 - 46360 / (3 * Real.sqrt 3)) * Real.pi := by
  let V : ℝ → ℝ := fun t ↦ harvestingCharge t / sinusoidalCap (1 / 2) t
  let C : ℝ → ℝ := sinusoidalCap (1 / 2)
  let Q : ℝ → ℝ := harvestingCharge
  have hC_diff : ∀ t : ℝ, HasDerivAt C (deriv C t) t := fun t ↦ by
    rw [deriv_sinusoidalCap]
    exact hasDerivAt_sinusoidalCap (1 / 2) t
  have hQ_diff : ∀ t : ℝ, DifferentiableAt ℝ Q t := fun t ↦
    (hasDerivAt_harvestingCharge t).differentiableAt
  have hV_diff : ∀ t : ℝ, DifferentiableAt ℝ V t := fun t ↦
    (hQ_diff t).div (hC_diff t).differentiableAt (sinusoidalCap_pos (1 / 2) t).ne'
  have hcap_eq : ∀ t : ℝ, capCurrent C V t = harvestingCurrent (1 / 2) t := by
    intro t
    have hQ_eq : Q = capCharge C V := by
      ext s
      rw [capCharge_apply]
      dsimp only [Q, V, C]
      exact (mul_div_cancel₀ _ (sinusoidalCap_pos (1 / 2) s).ne').symm
    rw [← deriv_capCharge_eq_capCurrent (hC_diff t).differentiableAt (hV_diff t), ← hQ_eq]
    exact (hasDerivAt_harvestingCharge t).deriv
  have hint1 : IntervalIntegrable (fun t ↦ V t * capCurrent C V t)
      MeasureTheory.volume 0 (4 * Real.pi) := by
    have hcont : Continuous (fun t ↦ V t * capCurrent C V t) := by
      have heq : (fun t ↦ V t * capCurrent C V t) =
          fun t ↦ V t * harvestingCurrent (1 / 2) t :=
        funext fun t ↦ by rw [hcap_eq t]
      rw [heq]
      have hIcont : Continuous (harvestingCurrent (1 / 2)) := by
        rw [harvestingCurrent_def]
        fun_prop
      exact (Differentiable.continuous hV_diff).mul hIcont
    exact hcont.intervalIntegrable 0 (4 * Real.pi)
  have hint2 : IntervalIntegrable (fun t ↦ (1 / 2) * deriv C t * V t ^ 2)
      MeasureTheory.volume 0 (4 * Real.pi) := by
    have hcont : Continuous (fun t ↦ (1 / 2) * deriv C t * V t ^ 2) := by
      have hdC : deriv C = fun t ↦ (1 / 2) * Real.cos ((1 / 2) * t) :=
        funext fun t ↦ deriv_sinusoidalCap (1 / 2) t
      rw [hdC]
      exact (continuous_const.mul (continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).mul
        ((Differentiable.continuous hV_diff).pow 2)
    exact hcont.intervalIntegrable 0 (4 * Real.pi)
  have hC_cyc : C 0 = C (4 * Real.pi) := by
    dsimp only [C]
    rw [sinusoidalCap_apply, sinusoidalCap_apply, mul_zero, Real.sin_zero]
    have harg : (1 / 2 : ℝ) * (4 * Real.pi) = 2 * Real.pi := by ring
    rw [harg, Real.sin_two_pi]
  have hV_cyc : V 0 = V (4 * Real.pi) := by
    dsimp only [V]
    rw [harvestingCharge_zero, harvestingCharge_four_pi, zero_div, zero_div]
  have hheq : (fun t ↦ V t * harvestingCurrent (1 / 2) t) =
      fun t ↦ V t * capCurrent C V t := funext fun t ↦ by rw [hcap_eq t]
  rw [hheq, cyclic_supplied_energy_eq_integral_half_derivCap
    (fun t _ ↦ hC_diff t) (fun t _ ↦ (hV_diff t).hasDerivAt) hint1 hint2 hC_cyc hV_cyc]
  let g : ℝ → ℝ := fun t ↦ (1 / 2) * deriv C t * V t ^ 2
  have hsubst := intervalIntegral.integral_comp_mul_left g (two_ne_zero (α := ℝ))
    (a := 0) (b := 2 * Real.pi)
  have hb1 : (2 : ℝ) * 0 = 0 := by ring
  have hb2 : (2 : ℝ) * (2 * Real.pi) = 4 * Real.pi := by ring
  rw [hb1, hb2, smul_eq_mul] at hsubst
  have htwo : ∫ t in (0 : ℝ)..(4 * Real.pi), g t =
      2 * ∫ u in (0 : ℝ)..(2 * Real.pi), g (2 * u) := by
    calc
      ∫ t in (0 : ℝ)..(4 * Real.pi), g t
        = 2 * (2⁻¹ * ∫ t in (0 : ℝ)..(4 * Real.pi), g t) := by ring
      _ = 2 * ∫ u in (0 : ℝ)..(2 * Real.pi), g (2 * u) := by rw [← hsubst]
  rw [htwo]
  let evenTerm : ℝ → ℝ :=
    fun u ↦ (1 / 2) * Real.cos u * (qSqEvenPoly (Real.sin u) / (2 + Real.sin u) ^ 2)
  let polyTerm : ℝ → ℝ := fun u ↦ (1 / 2) * qQuotPoly (Real.sin u)
  let inv1Term : ℝ → ℝ := fun u ↦ (26050 / 3) * (1 / (2 + Real.sin u))
  let inv2Term : ℝ → ℝ := fun u ↦ 1435 * (1 / (2 + Real.sin u) ^ 2)
  have hpoint : (fun u : ℝ ↦ 2 * g (2 * u)) =
      fun u ↦ evenTerm u + polyTerm u - inv1Term u + inv2Term u := by
    ext u
    dsimp only [g, V, C, evenTerm, polyTerm, inv1Term, inv2Term]
    rw [deriv_sinusoidalCap, sinusoidalCap_apply, harvestingCharge_two_mul]
    have harg : (1 / 2 : ℝ) * (2 * u) = u := by ring
    have hcap_ne : 2 + Real.sin u ≠ 0 := by linarith [Real.neg_one_le_sin u]
    have hsc : Real.sin u ^ 2 + Real.cos u ^ 2 = 1 := Real.sin_sq_add_cos_sq u
    have hdiv := poly_div_identity (Real.sin u)
    rw [harg, div_pow, qReduced_sq_decomp u]
    calc
      2 * ((1 / 2) * ((1 / 2) * Real.cos u) *
          ((qSqEvenPoly (Real.sin u) + Real.cos u * qSqOddPoly (Real.sin u)) /
            (2 + Real.sin u) ^ 2))
        = (1 / 2) * Real.cos u * (qSqEvenPoly (Real.sin u) / (2 + Real.sin u) ^ 2) +
            ((1 / 2) * qSqOddPoly (Real.sin u) * Real.cos u ^ 2) / (2 + Real.sin u) ^ 2 := by
          ring
      _ = (1 / 2) * Real.cos u * (qSqEvenPoly (Real.sin u) / (2 + Real.sin u) ^ 2) +
            ((1 / 2) * qSqOddPoly (Real.sin u) * (1 - Real.sin u ^ 2)) / (2 + Real.sin u) ^ 2 := by
          congr 2
          linear_combination ((1 / 2) * qSqOddPoly (Real.sin u)) * hsc
      _ = (1 / 2) * Real.cos u * (qSqEvenPoly (Real.sin u) / (2 + Real.sin u) ^ 2) +
            ((1 / 2) * qQuotPoly (Real.sin u) * (Real.sin u + 2) ^ 2 -
              (26050 / 3) * (Real.sin u + 2) + 1435) / (2 + Real.sin u) ^ 2 := by
          rw [hdiv]
      _ = (1 / 2) * Real.cos u * (qSqEvenPoly (Real.sin u) / (2 + Real.sin u) ^ 2) +
            (1 / 2) * qQuotPoly (Real.sin u) - (26050 / 3) * (1 / (2 + Real.sin u)) +
            1435 * (1 / (2 + Real.sin u) ^ 2) := by
          field_simp [hcap_ne]
          ring
  have hden1 : ∀ u : ℝ, 2 + Real.sin u ≠ 0 := fun u ↦ by linarith [Real.neg_one_le_sin u]
  have hden2 : ∀ u : ℝ, (2 + Real.sin u) ^ 2 ≠ 0 := fun u ↦ pow_ne_zero 2 (hden1 u)
  have hint_even : IntervalIntegrable evenTerm MeasureTheory.volume 0 (2 * Real.pi) := by
    have hcont : Continuous evenTerm := by
      dsimp only [evenTerm, qSqEvenPoly]
      fun_prop (disch := assumption)
    exact hcont.intervalIntegrable 0 (2 * Real.pi)
  have hint_poly : IntervalIntegrable polyTerm MeasureTheory.volume 0 (2 * Real.pi) := by
    have hcont : Continuous polyTerm := by
      dsimp only [polyTerm, qQuotPoly]
      fun_prop
    exact hcont.intervalIntegrable 0 (2 * Real.pi)
  have hint_inv1 : IntervalIntegrable inv1Term MeasureTheory.volume 0 (2 * Real.pi) := by
    have hcont : Continuous inv1Term := by
      dsimp only [inv1Term]
      fun_prop (disch := assumption)
    exact hcont.intervalIntegrable 0 (2 * Real.pi)
  have hint_inv2 : IntervalIntegrable inv2Term MeasureTheory.volume 0 (2 * Real.pi) := by
    have hcont : Continuous inv2Term := by
      dsimp only [inv2Term]
      fun_prop (disch := assumption)
    exact hcont.intervalIntegrable 0 (2 * Real.pi)
  have hmul_eq : (fun u : ℝ ↦ (2 : ℝ) * g (2 * u)) = fun u : ℝ ↦ 2 * g (2 * u) := rfl
  rw [← intervalIntegral.integral_const_mul, hmul_eq, hpoint,
    intervalIntegral.integral_add ((hint_even.add hint_poly).sub hint_inv1) hint_inv2,
    intervalIntegral.integral_sub (hint_even.add hint_poly) hint_inv1,
    intervalIntegral.integral_add hint_even hint_poly]
  have he1 : ∫ u in (0 : ℝ)..(2 * Real.pi), evenTerm u = 0 := integral_even_part_zero
  have he2 : ∫ u in (0 : ℝ)..(2 * Real.pi), polyTerm u = (53515 / 6) * Real.pi :=
    integral_half_qQuotPoly
  have he3 : ∫ u in (0 : ℝ)..(2 * Real.pi), inv1Term u =
      (26050 / 3) * (2 * Real.pi / Real.sqrt 3) := by
    dsimp only [inv1Term]
    rw [intervalIntegral.integral_const_mul, integral_inv_two_add_sin]
  have he4 : ∫ u in (0 : ℝ)..(2 * Real.pi), inv2Term u =
      1435 * (4 * Real.pi / (3 * Real.sqrt 3)) := by
    dsimp only [inv2Term]
    rw [intervalIntegral.integral_const_mul, integral_inv_two_add_sin_sq]
  rw [he1, he2, he3, he4]
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hs3]
  ring

private lemma sqrt_three_bounds :
    (173205 / 100000 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 1732051 / 1000000 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-- Quantitative bound on the one-cycle supplied energy under `harvestingCurrent`:
$\int_0^{4\pi} V(t)I(t)\,dt < -8 < 0$, confirming net energy extraction over a single cycle. -/
theorem integral_suppliedEnergy_harvestingCurrent_lt_neg_eight :
    ∫ t in (0 : ℝ)..(4 * Real.pi),
      (harvestingCharge t / sinusoidalCap (1 / 2) t) * harvestingCurrent (1 / 2) t < -8 := by
  rw [integral_suppliedEnergy_harvestingCurrent_exact]
  obtain ⟨_, hs3_lt⟩ := sqrt_three_bounds
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hpi : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hfrac : (46360000000 / 5196153 : ℝ) < 46360 / (3 * Real.sqrt 3) := by
    calc
      (46360000000 / 5196153 : ℝ) = 46360 / (3 * (1732051 / 1000000)) := by norm_num
      _ < 46360 / (3 * Real.sqrt 3) := by gcongr
  have hcoeff : (53515 / 6 - 46360 / (3 * Real.sqrt 3) : ℝ) < -5 / 2 := by linarith
  nlinarith

/-- The cycle-averaged supplied power $\frac{1}{T}\int_0^T V(t)I(t)\,dt$ ($T = 4\pi$) for the
energy-harvesting current profile lies strictly in $(-3/4, -7/10)$
(numerically $\approx -0.7049$). -/
theorem cycleAveragePower_harvestingCurrent_bounds :
    -(3 / 4 : ℝ) <
      (1 / (4 * Real.pi)) *
        (∫ t in (0 : ℝ)..(4 * Real.pi),
          (harvestingCharge t / sinusoidalCap (1 / 2) t) * harvestingCurrent (1 / 2) t) ∧
    (1 / (4 * Real.pi)) *
        (∫ t in (0 : ℝ)..(4 * Real.pi),
          (harvestingCharge t / sinusoidalCap (1 / 2) t) * harvestingCurrent (1 / 2) t) <
      -(7 / 10 : ℝ) := by
  rw [integral_suppliedEnergy_harvestingCurrent_exact]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsimp : (1 / (4 * Real.pi)) * ((53515 / 6 - 46360 / (3 * Real.sqrt 3)) * Real.pi) =
      (1 / 4 : ℝ) * (53515 / 6 - 46360 / (3 * Real.sqrt 3)) := by
    field_simp [hpi]
  rw [hsimp]
  obtain ⟨hs3_gt, hs3_lt⟩ := sqrt_three_bounds
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : (46360000000 / 5196153 : ℝ) < 46360 / (3 * Real.sqrt 3) := by
    calc
      (46360000000 / 5196153 : ℝ) = 46360 / (3 * (1732051 / 1000000)) := by norm_num
      _ < 46360 / (3 * Real.sqrt 3) := by gcongr
  have h2 : (46360 / (3 * Real.sqrt 3) : ℝ) < 4636000000 / 519615 := by
    calc
      (46360 / (3 * Real.sqrt 3) : ℝ) < 46360 / (3 * (173205 / 100000)) := by gcongr
      _ = 4636000000 / 519615 := by norm_num
  constructor
  · linarith
  · linarith

/-- Linear multi-cycle energy scaling: over $n$ consecutive cycles $[0, n \cdot 4\pi]$, the
supplied electrical energy equals $n$ times the single-cycle supplied energy. -/
theorem multiCycle_suppliedEnergy_harvestingCurrent (n : ℕ) :
    ∫ t in (0 : ℝ)..((n : ℝ) * (4 * Real.pi)),
      (harvestingCharge t / sinusoidalCap (1 / 2) t) * harvestingCurrent (1 / 2) t =
      (n : ℝ) *
        (∫ t in (0 : ℝ)..(4 * Real.pi),
          (harvestingCharge t / sinusoidalCap (1 / 2) t) * harvestingCurrent (1 / 2) t) := by
  let p : ℝ → ℝ := fun t ↦
    (harvestingCharge t / sinusoidalCap (1 / 2) t) * harvestingCurrent (1 / 2) t
  have hp_cont : Continuous p := by
    have hQcont : Continuous harvestingCharge := by
      rw [harvestingCharge_def]
      fun_prop
    have hIcont : Continuous (harvestingCurrent (1 / 2)) := by
      rw [harvestingCurrent_def]
      fun_prop
    have hCcont : Continuous (sinusoidalCap (1 / 2)) := by
      rw [sinusoidalCap_def]
      fun_prop
    exact (hQcont.div hCcont (fun t ↦ (sinusoidalCap_pos (1 / 2) t).ne')).mul hIcont
  have hp_per : ∀ t : ℝ, p (t + 4 * Real.pi) = p t := by
    intro t
    dsimp only [p]
    rw [harvestingCharge_periodic]
    have hC : sinusoidalCap (1 / 2) (t + 4 * Real.pi) = sinusoidalCap (1 / 2) t := by
      rw [sinusoidalCap_apply, sinusoidalCap_apply]
      have harg : (1 / 2 : ℝ) * (t + 4 * Real.pi) = (1 / 2) * t + 2 * Real.pi := by ring
      rw [harg, Real.sin_add_two_pi]
    have hI : harvestingCurrent (1 / 2) (t + 4 * Real.pi) = harvestingCurrent (1 / 2) t := by
      simp only [harvestingCurrent_apply]
      have ha1 : (1 / 2 : ℝ) * (t + 4 * Real.pi) = (1 / 2) * t + 2 * Real.pi := by ring
      have ha2 : 2 * (1 / 2 : ℝ) * (t + 4 * Real.pi) =
          2 * (1 / 2) * t + (2 : ℕ) * (2 * Real.pi) := by
        push_cast
        ring
      have ha3 : 3 * (1 / 2 : ℝ) * (t + 4 * Real.pi) =
          3 * (1 / 2) * t + (3 : ℕ) * (2 * Real.pi) := by
        push_cast
        ring
      have ha4 : 4 * (1 / 2 : ℝ) * (t + 4 * Real.pi) =
          4 * (1 / 2) * t + (4 : ℕ) * (2 * Real.pi) := by
        push_cast
        ring
      rw [ha1, ha2, ha3, ha4, Real.sin_add_two_pi, Real.cos_add_two_pi,
        Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi,
        Real.cos_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi]
    rw [hC, hI]
  have hper_nat : ∀ (j : ℕ) (t : ℝ), p (t + (j : ℝ) * (4 * Real.pi)) = p t := by
    intro j t
    induction j with
    | zero => simp
    | succ m ihm =>
      have harg : t + ((m + 1 : ℕ) : ℝ) * (4 * Real.pi) =
          (t + (m : ℝ) * (4 * Real.pi)) + 4 * Real.pi := by
        push_cast
        ring
      rw [harg, hp_per, ihm]
  induction n with
  | zero =>
    simp
  | succ k ih =>
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hp_cont.intervalIntegrable 0 ((k : ℝ) * (4 * Real.pi)))
      (hp_cont.intervalIntegrable ((k : ℝ) * (4 * Real.pi))
        (((k + 1 : ℕ) : ℝ) * (4 * Real.pi)))
    have hshift : ∫ t in ((k : ℝ) * (4 * Real.pi))..(((k + 1 : ℕ) : ℝ) * (4 * Real.pi)), p t =
        ∫ t in (0 : ℝ)..(4 * Real.pi), p t := by
      have hcomp : ∫ t in (0 : ℝ)..(4 * Real.pi), p (t + (k : ℝ) * (4 * Real.pi)) =
          ∫ t in (0 + (k : ℝ) * (4 * Real.pi))..(4 * Real.pi + (k : ℝ) * (4 * Real.pi)), p t :=
        intervalIntegral.integral_comp_add_right p ((k : ℝ) * (4 * Real.pi))
      have hper_k : (fun t : ℝ ↦ p (t + (k : ℝ) * (4 * Real.pi))) = p :=
        funext fun t ↦ hper_nat k t
      rw [hper_k, zero_add, show 4 * Real.pi + (k : ℝ) * (4 * Real.pi) =
        ((k + 1 : ℕ) : ℝ) * (4 * Real.pi) by push_cast; ring] at hcomp
      exact hcomp.symm
    change ∫ t in (0 : ℝ)..(((k + 1 : ℕ) : ℝ) * (4 * Real.pi)), p t =
      (((k + 1 : ℕ) : ℝ)) * ∫ t in (0 : ℝ)..(4 * Real.pi), p t
    rw [← hsplit, ih, hshift]
    push_cast
    ring

end Papers.arxiv_2210_14057

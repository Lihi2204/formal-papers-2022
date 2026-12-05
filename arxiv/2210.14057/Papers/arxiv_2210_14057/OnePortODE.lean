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

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# One-Port Time-Varying Capacitor ODE, Complete Solution, and Gauge Symmetry

This module formalizes Sections 1 and 3 of Dimitri Jeltsema, *Time-Varying Capacitors as Lossless
Two-Port Devices* (`arXiv:2210.14057v1`), proving all results under standard Lean axioms on
real-valued functions and Lebesgue interval integrals.

Starting from the classical linear time-varying capacitor charge-voltage relation $Q(t) = C(t)V(t)$
and its time derivative $I(t) = C(t)\dot{V}(t) + \dot{C}(t)V(t)$, we contrast the constitutive
charge with the causal voltage-derivative convolution $C * \dot{V}$ for constant capacitance,
classify the current-voltage equation on nonvanishing capacitance domains as a scalar first-order
linear ordinary differential equation for $V(t)$ driven by $f(t) = I(t)/C(t)$, and establish both
the general integrating-factor equivalence and the charge-accumulation integral formula on arbitrary
order-connected time domains (together with two-sided derivative specializations on open domains).
Specializing to the linearly increasing ramp capacitance $C(t) = C_0 + \varphi t$ under the
particular current $I(t) = (C_0 + 2\varphi t)a$, we derive the unique complete voltage solution
$V(t) = at + \frac{C_0}{C_0 + \varphi t}V_0$ and show that evaluating its current at $t = 0$ yields
$I(0) = C_0 a$, resolving the apparent $t = 0$ discrepancy that arises when the homogeneous
transient is omitted. Finally, we prove charge accumulation from current integration, continuity of
accumulated charge for locally integrable currents, and the failure of electrostatic gauge
invariance $V \mapsto V + \Psi$ whenever $C(t)$ is nonconstant.

## Main declarations

- **Core definitions and evaluation API**:
  - `Papers.arxiv_2210_14057.capCharge`, `Papers.arxiv_2210_14057.capCharge_def`,
    `Papers.arxiv_2210_14057.capCharge_apply`:
    classical constitutive charge $Q(t) = C(t)V(t)$.
  - `Papers.arxiv_2210_14057.causalVoltageDerivConv`,
    `Papers.arxiv_2210_14057.causalVoltageDerivConv_def`,
    `Papers.arxiv_2210_14057.causalVoltageDerivConv_apply`:
    causal convolution $\int_0^t C(t - \tau)\dot{V}(\tau)\,d\tau$.
  - `Papers.arxiv_2210_14057.capCurrent`, `Papers.arxiv_2210_14057.capCurrent_def`,
    `Papers.arxiv_2210_14057.capCurrent_apply`:
    one-port capacitive current $I(t) = C(t)\dot{V}(t) + \dot{C}(t)V(t)$.
  - `Papers.arxiv_2210_14057.linearRampCap`, `Papers.arxiv_2210_14057.linearRampCap_def`,
    `Papers.arxiv_2210_14057.linearRampCap_apply`:
    linearly varying capacitance $C(t) = C_0 + \varphi t$.
  - `Papers.arxiv_2210_14057.capVoltageForcing`,
    `Papers.arxiv_2210_14057.capVoltageForcing_def`,
    `Papers.arxiv_2210_14057.capVoltageForcing_apply`:
    normalized current forcing $f(t) = I(t)/C(t)$.
  - `Papers.arxiv_2210_14057.integratingFactorVoltage`,
    `Papers.arxiv_2210_14057.integratingFactorVoltage_def`,
    `Papers.arxiv_2210_14057.integratingFactorVoltage_apply`,
    `Papers.arxiv_2210_14057.integratingFactorVoltage_self`:
    general integrating-factor voltage formula
    $e^{-\alpha(t)}\int_{t_0}^t e^{\alpha(\tau)}f(\tau)\,d\tau + \gamma e^{-\alpha(t)}$.
  - `Papers.arxiv_2210_14057.rampParticularCurrent`,
    `Papers.arxiv_2210_14057.rampParticularCurrent_def`,
    `Papers.arxiv_2210_14057.rampParticularCurrent_apply`:
    ramp particular current $I(t) = (C_0 + 2\varphi t)a$.
  - `Papers.arxiv_2210_14057.rampCompleteVoltage`,
    `Papers.arxiv_2210_14057.rampCompleteVoltage_def`,
    `Papers.arxiv_2210_14057.rampCompleteVoltage_apply`,
    `Papers.arxiv_2210_14057.rampCompleteVoltage_zero`:
    complete ramp voltage $V(t) = at + \frac{C_0}{C_0 + \varphi t}V_0$.
- **Constitutive derivative and linear ramp capacitance**:
  - `Papers.arxiv_2210_14057.hasDerivAt_capCharge`,
    `Papers.arxiv_2210_14057.deriv_capCharge_eq_capCurrent`.
  - `Papers.arxiv_2210_14057.hasDerivAt_linearRampCap`,
    `Papers.arxiv_2210_14057.deriv_linearRampCap`.
  - `Papers.arxiv_2210_14057.capCurrent_linearRampCap`,
    `Papers.arxiv_2210_14057.deriv_capCharge_linearRampCap`.
  - `Papers.arxiv_2210_14057.capCurrent_linearRampCap_zero`,
    `Papers.arxiv_2210_14057.capCurrent_linearRampCap_zero_eq_mul_deriv_iff`,
    `Papers.arxiv_2210_14057.capCurrent_linearRampCap_zero_ne_mul_deriv`.
  - `Papers.arxiv_2210_14057.causalVoltageDerivConv_const_cap`,
    `Papers.arxiv_2210_14057.causalVoltageDerivConv_const_cap_ne_capCharge`.
- **Scalar linear ODE and complete integrating-factor solution**:
  - `Papers.arxiv_2210_14057.capCurrent_eq_iff_voltage_ode`.
  - `Papers.arxiv_2210_14057.voltage_ode_iff_integratingFactorVoltage`,
    `Papers.arxiv_2210_14057.voltage_ode_ivp_iff_integratingFactorVoltage`,
    `Papers.arxiv_2210_14057.voltage_ode_open_iff_integratingFactorVoltage`,
    `Papers.arxiv_2210_14057.voltage_ode_open_ivp_iff_integratingFactorVoltage`.
  - `Papers.arxiv_2210_14057.voltage_ode_iff_charge_integral_div_cap`,
    `Papers.arxiv_2210_14057.voltage_ode_open_iff_charge_integral_div_cap`.
- **Complete solution of the ramp-capacitance example**:
  - `Papers.arxiv_2210_14057.capCurrent_linearRampCap_linear_voltage`,
    `Papers.arxiv_2210_14057.deriv_capCharge_linearRampCap_linear_voltage`.
  - `Papers.arxiv_2210_14057.hasDerivAt_rampCompleteVoltage`,
    `Papers.arxiv_2210_14057.deriv_rampCompleteVoltage`.
  - `Papers.arxiv_2210_14057.rampCompleteVoltage_solves_voltage_ode_iff`,
    `Papers.arxiv_2210_14057.rampCompleteVoltage_solves_voltage_ode_on_Ici_iff`,
    `Papers.arxiv_2210_14057.rampCompleteVoltage_solves_voltage_ode_open_iff`,
    `Papers.arxiv_2210_14057.rampCompleteVoltage_solves_voltage_ode_on_Ioi_neg_div_iff`.
  - `Papers.arxiv_2210_14057.capCurrent_rampCompleteVoltage_zero`.
- **Physical causality and charge accumulation**:
  - `Papers.arxiv_2210_14057.charge_eq_initial_add_integral`,
    `Papers.arxiv_2210_14057.continuous_accumulatedCharge_of_locallyIntegrable`.
- **Violation of gauge symmetry**:
  - `Papers.arxiv_2210_14057.deriv_capCharge_add_const`,
    `Papers.arxiv_2210_14057.deriv_capCharge_ne_add_const_iff`,
    `Papers.arxiv_2210_14057.gauge_invariant_capCharge_iff_const`.

## Source correspondence

Corresponds to Dimitri Jeltsema, *Time-Varying Capacitors as Lossless Two-Port Devices*,
`arXiv:2210.14057v1` (`Jeltsema_TV_caps_V10.tex`, lines 35–122):
- Section 1: `\label{eq:QvsV}`, and `\label{eq:LTVcap0}`.
- Section 3: `\label{eq:diff_VC}` and the integrating-factor general
  solution (lines 75–84).
- Section 3.1: `\label{eq:Iwrong}` and the complete ramp voltage
  solution (Eq. (9), lines 85–98).
- Section 3.2: `\label{eq:QvsI}` and continuous charge accumulation (lines 99–106).
- Section 3.3: `\label{eq:gauge_fail}` and gauge invariance iff constant capacitance
  (lines 107–121).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_14057

/-! ### Core Definitions and Evaluation API -/

/-- Classical constitutive charge-voltage relation $Q(t) = C(t)V(t)$ of a linear time-varying
capacitor. -/
def capCharge (C V : ℝ → ℝ) (t : ℝ) : ℝ :=
  C t * V t

theorem capCharge_def (C V : ℝ → ℝ) : capCharge C V = fun t ↦ C t * V t :=
  rfl

@[simp, grind =]
theorem capCharge_apply (C V : ℝ → ℝ) (t : ℝ) : capCharge C V t = C t * V t :=
  rfl

/-- Causal convolution $\int_0^t C(t - \tau)\dot{V}(\tau)\,d\tau$ between a time-varying
capacitance $C$ and the voltage derivative $\dot{V}$. -/
noncomputable def causalVoltageDerivConv (C V : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, C (t - τ) * deriv V τ

theorem causalVoltageDerivConv_def (C V : ℝ → ℝ) :
    causalVoltageDerivConv C V = fun t ↦ ∫ τ in (0 : ℝ)..t, C (t - τ) * deriv V τ :=
  rfl

@[simp, grind =]
theorem causalVoltageDerivConv_apply (C V : ℝ → ℝ) (t : ℝ) :
    causalVoltageDerivConv C V t = ∫ τ in (0 : ℝ)..t, C (t - τ) * deriv V τ :=
  rfl

/-- One-port capacitive current $I(t) = C(t)\dot{V}(t) + \dot{C}(t)V(t)$ obtained by
differentiating $Q(t) = C(t)V(t)$ via the product rule. -/
noncomputable def capCurrent (C V : ℝ → ℝ) (t : ℝ) : ℝ :=
  C t * deriv V t + deriv C t * V t

theorem capCurrent_def (C V : ℝ → ℝ) :
    capCurrent C V = fun t ↦ C t * deriv V t + deriv C t * V t :=
  rfl

@[simp, grind =]
theorem capCurrent_apply (C V : ℝ → ℝ) (t : ℝ) :
    capCurrent C V t = C t * deriv V t + deriv C t * V t :=
  rfl

/-- Linearly varying ramp capacitance $C(t) = C_0 + \varphi t$ with initial value $C_0$ and rate
$\varphi$. -/
def linearRampCap (C₀ φ : ℝ) (t : ℝ) : ℝ :=
  C₀ + φ * t

theorem linearRampCap_def (C₀ φ : ℝ) : linearRampCap C₀ φ = fun t ↦ C₀ + φ * t :=
  rfl

@[simp, grind =]
theorem linearRampCap_apply (C₀ φ t : ℝ) : linearRampCap C₀ φ t = C₀ + φ * t :=
  rfl

/-- Normalized current forcing $f(t) = I(t)/C(t)$ appearing on the right-hand side of the scalar
linear capacitor voltage ordinary differential equation. -/
noncomputable def capVoltageForcing (C I : ℝ → ℝ) (t : ℝ) : ℝ :=
  I t / C t

theorem capVoltageForcing_def (C I : ℝ → ℝ) : capVoltageForcing C I = fun t ↦ I t / C t :=
  rfl

@[simp, grind =]
theorem capVoltageForcing_apply (C I : ℝ → ℝ) (t : ℝ) : capVoltageForcing C I t = I t / C t :=
  rfl

/-- General integrating-factor voltage formula
$V(t) = e^{-\alpha(t)}\int_{t_0}^t e^{\alpha(\tau)}f(\tau)\,d\tau + \gamma e^{-\alpha(t)}$
anchored at $t_0$ with homogeneous constant $\gamma$. -/
noncomputable def integratingFactorVoltage (α f : ℝ → ℝ) (t₀ γ : ℝ) (t : ℝ) : ℝ :=
  Real.exp (-α t) * (∫ τ in t₀..t, Real.exp (α τ) * f τ) + γ * Real.exp (-α t)

theorem integratingFactorVoltage_def (α f : ℝ → ℝ) (t₀ γ : ℝ) :
    integratingFactorVoltage α f t₀ γ =
      fun t ↦ Real.exp (-α t) * (∫ τ in t₀..t, Real.exp (α τ) * f τ) + γ * Real.exp (-α t) :=
  rfl

@[simp, grind =]
theorem integratingFactorVoltage_apply (α f : ℝ → ℝ) (t₀ γ t : ℝ) :
    integratingFactorVoltage α f t₀ γ t =
      Real.exp (-α t) * (∫ τ in t₀..t, Real.exp (α τ) * f τ) + γ * Real.exp (-α t) :=
  rfl

/-- Evaluating `integratingFactorVoltage α f t₀ γ` at the anchor time `t₀` gives
`γ * Real.exp (-α t₀)`. -/
theorem integratingFactorVoltage_self (α f : ℝ → ℝ) (t₀ γ : ℝ) :
    integratingFactorVoltage α f t₀ γ t₀ = γ * Real.exp (-α t₀) := by
  simp [integratingFactorVoltage_apply]

/-- Particular current $I(t) = (C_0 + 2\varphi t)a$ associated with applying the linear voltage
$V(t) = at$ to the ramp capacitance $C(t) = C_0 + \varphi t$. -/
def rampParticularCurrent (C₀ φ a : ℝ) (t : ℝ) : ℝ :=
  (C₀ + 2 * φ * t) * a

theorem rampParticularCurrent_def (C₀ φ a : ℝ) :
    rampParticularCurrent C₀ φ a = fun t ↦ (C₀ + 2 * φ * t) * a :=
  rfl

@[simp, grind =]
theorem rampParticularCurrent_apply (C₀ φ a t : ℝ) :
    rampParticularCurrent C₀ φ a t = (C₀ + 2 * φ * t) * a :=
  rfl

/-- Complete voltage solution $V(t) = at + \frac{C_0}{C_0 + \varphi t}V_0$ for the ramp
capacitance $C(t) = C_0 + \varphi t$ driven by the current $I(t) = (C_0 + 2\varphi t)a$ from
initial voltage $V(0) = V_0$. -/
noncomputable def rampCompleteVoltage (C₀ φ a V₀ : ℝ) (t : ℝ) : ℝ :=
  a * t + C₀ / linearRampCap C₀ φ t * V₀

theorem rampCompleteVoltage_def (C₀ φ a V₀ : ℝ) :
    rampCompleteVoltage C₀ φ a V₀ = fun t ↦ a * t + C₀ / linearRampCap C₀ φ t * V₀ :=
  rfl

@[simp, grind =]
theorem rampCompleteVoltage_apply (C₀ φ a V₀ t : ℝ) :
    rampCompleteVoltage C₀ φ a V₀ t = a * t + C₀ / linearRampCap C₀ φ t * V₀ :=
  rfl

/-- Whenever $C_0 \neq 0$, evaluating `rampCompleteVoltage C₀ φ a V₀` at $t = 0$ recovers $V_0$. -/
theorem rampCompleteVoltage_zero {C₀ : ℝ} (hC₀ : C₀ ≠ 0) (φ a V₀ : ℝ) :
    rampCompleteVoltage C₀ φ a V₀ 0 = V₀ := by
  simp [rampCompleteVoltage_apply, linearRampCap_apply, div_self hC₀]

/-! ### Section 1: Constitutive Derivative and Linear Ramp Capacitance -/

/-- Product-rule derivative of the capacitive charge $Q(t) = C(t)V(t)$ when $C$ has derivative
$c'$ and $V$ has derivative $v'$ at $t$. -/
theorem hasDerivAt_capCharge {C V : ℝ → ℝ} {c' v' t : ℝ} (hC : HasDerivAt C c' t)
    (hV : HasDerivAt V v' t) : HasDerivAt (capCharge C V) (C t * v' + c' * V t) t := by
  simpa only [capCharge_def, add_comm] using hC.fun_mul hV

/-- When $C$ and $V$ are differentiable at $t$, the time derivative of the constitutive charge
$Q(t) = C(t)V(t)$ equals the capacitive current $C(t)\dot{V}(t) + \dot{C}(t)V(t)$. -/
theorem deriv_capCharge_eq_capCurrent {C V : ℝ → ℝ} {t : ℝ} (hC : DifferentiableAt ℝ C t)
    (hV : DifferentiableAt ℝ V t) : deriv (capCharge C V) t = capCurrent C V t :=
  (hasDerivAt_capCharge hC.hasDerivAt hV.hasDerivAt).deriv

/-- The linearly varying capacitance $C(t) = C_0 + \varphi t$ has derivative $\varphi$ at every
time $t$. -/
theorem hasDerivAt_linearRampCap (C₀ φ t : ℝ) : HasDerivAt (linearRampCap C₀ φ) φ t := by
  simpa only [linearRampCap_def, zero_add] using
    (hasDerivAt_const t C₀).fun_add (hasDerivAt_const_mul φ)

/-- The derivative of `linearRampCap C₀ φ` at any time `t` is `φ`. -/
@[simp]
theorem deriv_linearRampCap (C₀ φ t : ℝ) : deriv (linearRampCap C₀ φ) t = φ :=
  (hasDerivAt_linearRampCap C₀ φ t).deriv

/-- For a linearly varying capacitance $C(t) = C_0 + \varphi t$, the capacitive current expands as
$C_0\dot{V}(t) + \varphi t\dot{V}(t) + \varphi V(t)$. -/
theorem capCurrent_linearRampCap (C₀ φ : ℝ) (V : ℝ → ℝ) (t : ℝ) :
    capCurrent (linearRampCap C₀ φ) V t = C₀ * deriv V t + φ * t * deriv V t + φ * V t := by
  rw [capCurrent_apply, linearRampCap_apply, deriv_linearRampCap]
  ring

/-- When $V$ is differentiable at $t$, the derivative of the charge on $C(t) = C_0 + \varphi t$ is
$C_0\dot{V}(t) + \varphi t\dot{V}(t) + \varphi V(t)$. -/
theorem deriv_capCharge_linearRampCap (C₀ φ : ℝ) {V : ℝ → ℝ} {t : ℝ}
    (hV : DifferentiableAt ℝ V t) :
    deriv (capCharge (linearRampCap C₀ φ) V) t = C₀ * deriv V t + φ * t * deriv V t + φ * V t := by
  rw [deriv_capCharge_eq_capCurrent (hasDerivAt_linearRampCap C₀ φ t).differentiableAt hV,
    capCurrent_linearRampCap]

/-- Evaluating the capacitive current for $C(t) = C_0 + \varphi t$ at $t = 0$ gives
$I(0) = C_0\dot{V}(0) + \varphi V(0)$. -/
theorem capCurrent_linearRampCap_zero (C₀ φ : ℝ) (V : ℝ → ℝ) :
    capCurrent (linearRampCap C₀ φ) V 0 = C₀ * deriv V 0 + φ * V 0 := by
  rw [capCurrent_linearRampCap]
  ring

/-- At $t = 0$, the ramp capacitive current $C_0\dot{V}(0) + \varphi V(0)$ coincides with the
frozen-capacitance expression $C_0\dot{V}(0)$ if and only if $\varphi = 0$ or $V(0) = 0$. -/
theorem capCurrent_linearRampCap_zero_eq_mul_deriv_iff (C₀ φ : ℝ) (V : ℝ → ℝ) :
    capCurrent (linearRampCap C₀ φ) V 0 = C₀ * deriv V 0 ↔ φ = 0 ∨ V 0 = 0 := by
  rw [capCurrent_linearRampCap_zero, add_eq_left, mul_eq_zero]

/-- For strictly positive ramp rate $\varphi > 0$ and nonzero initial voltage $V(0) \neq 0$, the
initial capacitive current differs from $C_0\dot{V}(0)$. -/
theorem capCurrent_linearRampCap_zero_ne_mul_deriv (C₀ : ℝ) {φ : ℝ} {V : ℝ → ℝ} (hφ : 0 < φ)
    (hV₀ : V 0 ≠ 0) : capCurrent (linearRampCap C₀ φ) V 0 ≠ C₀ * deriv V 0 := by
  rw [ne_eq, capCurrent_linearRampCap_zero_eq_mul_deriv_iff]
  push Not
  exact ⟨hφ.ne', hV₀⟩

/-- For constant capacitance $C(t) = C_0$, the causal voltage-derivative convolution evaluates to
$C_0(V(t) - V(0))$ by the fundamental theorem of calculus. -/
theorem causalVoltageDerivConv_const_cap (C₀ : ℝ) {V : ℝ → ℝ} {t : ℝ}
    (hV : ∀ τ ∈ Set.uIcc 0 t, HasDerivAt V (deriv V τ) τ)
    (hint : IntervalIntegrable (deriv V) MeasureTheory.volume 0 t) :
    causalVoltageDerivConv (fun _ ↦ C₀) V t = C₀ * (V t - V 0) := by
  rw [causalVoltageDerivConv_apply, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hV hint]

/-- Whenever $C_0 \neq 0$ and $V(0) \neq 0$, the causal voltage-derivative convolution
$C_0(V(t) - V(0))$ disagrees with the constitutive charge $C_0 V(t)$ for constant capacitance. -/
theorem causalVoltageDerivConv_const_cap_ne_capCharge {C₀ : ℝ} {V : ℝ → ℝ} {t : ℝ}
    (hV : ∀ τ ∈ Set.uIcc 0 t, HasDerivAt V (deriv V τ) τ)
    (hint : IntervalIntegrable (deriv V) MeasureTheory.volume 0 t)
    (hC₀ : C₀ ≠ 0) (hV₀ : V 0 ≠ 0) :
    causalVoltageDerivConv (fun _ ↦ C₀) V t ≠ capCharge (fun _ ↦ C₀) V t := by
  rw [causalVoltageDerivConv_const_cap C₀ hV hint, capCharge_apply]
  intro heq
  have hsub : C₀ * V 0 = 0 := by linarith
  exact mul_ne_zero hC₀ hV₀ hsub

/-! ### Private Calculus Helpers on Order-Connected Domains -/

private noncomputable def clampToUIcc (g : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  g (max (min a b) (min (max a b) x))

private lemma continuous_clampToUIcc {g : ℝ → ℝ} {a b : ℝ} (hg : ContinuousOn g (Set.uIcc a b)) :
    Continuous (clampToUIcc g a b) := by
  have hmap : Continuous (fun x : ℝ ↦ max (min a b) (min (max a b) x)) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hmem : ∀ x : ℝ, max (min a b) (min (max a b) x) ∈ Set.uIcc a b := by
    intro x
    rw [Set.uIcc]
    exact ⟨le_max_left _ _, max_le min_le_max (min_le_left _ _)⟩
  exact hg.comp_continuous hmap hmem

private lemma clampToUIcc_eq_of_mem {g : ℝ → ℝ} {a b x : ℝ} (hx : x ∈ Set.uIcc a b) :
    clampToUIcc g a b x = g x := by
  rw [Set.uIcc] at hx
  simp only [clampToUIcc, min_eq_right hx.2, max_eq_right hx.1]

/-- On an order-connected set `J` containing `t₀`, if `g` is continuous on `J`, then the primitive
`s ↦ ∫ τ in t₀..s, g τ` has `HasDerivWithinAt` equal to `g t` within `J` at every `t ∈ J`. -/
private lemma hasDerivWithinAt_intervalIntegral_of_ordConnected {J : Set ℝ} {g : ℝ → ℝ} {t₀ t : ℝ}
    (hJ : J.OrdConnected) (ht₀ : t₀ ∈ J) (hg : ContinuousOn g J) (ht : t ∈ J) :
    HasDerivWithinAt (fun s ↦ ∫ τ in t₀..s, g τ) (g t) J t := by
  have hex_right : (∃ b ∈ J, t < b) ∨ ∀ s ∈ J, s ≤ t := by
    by_cases h : ∃ b ∈ J, t < b
    · exact Or.inl h
    · push Not at h
      exact Or.inr h
  have hex_left : (∃ a ∈ J, a < t) ∨ ∀ s ∈ J, t ≤ s := by
    by_cases h : ∃ a ∈ J, a < t
    · exact Or.inl h
    · push Not at h
      exact Or.inr h
  obtain ⟨b₁, hb₁J, htb₁⟩ : ∃ b₁ ∈ J, (t < b₁ ∨ ∀ s ∈ J, s ≤ b₁) ∧ t ≤ b₁ := by
    rcases hex_right with ⟨b, hbJ, htb⟩ | hall
    · exact ⟨b, hbJ, Or.inl htb, htb.le⟩
    · exact ⟨t, ht, Or.inr hall, le_rfl⟩
  obtain ⟨a₁, ha₁J, ha₁t⟩ : ∃ a₁ ∈ J, (a₁ < t ∨ ∀ s ∈ J, a₁ ≤ s) ∧ a₁ ≤ t := by
    rcases hex_left with ⟨a, haJ, hat⟩ | hall
    · exact ⟨a, haJ, Or.inl hat, hat.le⟩
    · exact ⟨t, ht, Or.inr hall, le_rfl⟩
  let A := min a₁ t₀
  let B := max b₁ t₀
  have hAJ : A ∈ J := by
    rcases min_choice a₁ t₀ with hA | hA <;> simpa only [A, hA]
  have hBJ : B ∈ J := by
    rcases max_choice b₁ t₀ with hB | hB <;> simpa only [B, hB]
  have hAB : A ≤ B := (min_le_right a₁ t₀).trans (le_max_right b₁ t₀)
  have hsubJ : Set.uIcc A B ⊆ J := hJ.uIcc_subset hAJ hBJ
  have ht₀AB : t₀ ∈ Set.uIcc A B := by
    rw [Set.uIcc_of_le hAB]
    exact ⟨min_le_right a₁ t₀, le_max_right b₁ t₀⟩
  have htAB : t ∈ Set.uIcc A B := by
    rw [Set.uIcc_of_le hAB]
    exact ⟨(min_le_left a₁ t₀).trans ha₁t.2, htb₁.2.trans (le_max_left b₁ t₀)⟩
  let G := clampToUIcc g A B
  have hGcont : Continuous G := continuous_clampToUIcc (hg.mono hsubJ)
  have hGderiv : HasDerivWithinAt (fun s ↦ ∫ τ in t₀..s, G τ) (g t) J t := by
    have hGt : G t = g t := clampToUIcc_eq_of_mem htAB
    rw [← hGt]
    exact (hGcont.integral_hasStrictDerivAt t₀ t).hasDerivAt.hasDerivWithinAt
  refine hGderiv.congr_of_eventuallyEq ?_ (by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    exact (clampToUIcc_eq_of_mem (Set.uIcc_subset_uIcc ht₀AB htAB hτ)).symm)
  have hev : ∀ᶠ s in nhdsWithin t J, s ∈ Set.uIcc A B := by
    have hmemJ : ∀ᶠ s in nhdsWithin t J, s ∈ J := eventually_mem_nhdsWithin
    have hupper : ∀ᶠ s in nhdsWithin t J, s ≤ B := by
      rcases htb₁.1 with hlt | hall
      · have hltB : t < B := hlt.trans_le (le_max_left b₁ t₀)
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hltB)] with s hs using le_of_lt hs
      · filter_upwards [hmemJ] with s hsJ using (hall s hsJ).trans (le_max_left b₁ t₀)
    have hlower : ∀ᶠ s in nhdsWithin t J, A ≤ s := by
      rcases ha₁t.1 with hlt | hall
      · have hltA : A < t := (min_le_left a₁ t₀).trans_lt hlt
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hltA)] with s hs using le_of_lt hs
      · filter_upwards [hmemJ] with s hsJ using (min_le_left a₁ t₀).trans (hall s hsJ)
    filter_upwards [hlower, hupper] with s hsA hsB
    rw [Set.uIcc_of_le hAB]
    exact ⟨hsA, hsB⟩
  filter_upwards [hev] with s hsAB
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  exact (clampToUIcc_eq_of_mem (Set.uIcc_subset_uIcc ht₀AB hsAB hτ)).symm

/-- If a real function has zero derivative within an order-connected set `J` at every point of `J`,
then it is constant on `J`. -/
private lemma eq_of_hasDerivWithinAt_zero_of_ordConnected {J : Set ℝ} {g : ℝ → ℝ}
    (hJ : J.OrdConnected) (hg : ∀ t ∈ J, HasDerivWithinAt g 0 J t) {x y : ℝ}
    (hx : x ∈ J) (hy : y ∈ J) : g x = g y := by
  have hconv : Convex ℝ J := hJ.convex
  have hbound : ∀ t ∈ J, ‖(0 : ℝ)‖ ≤ (0 : ℝ) := fun _ _ ↦ by simp
  have hnorm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg hbound hconv hx hy
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
  exact hnorm.symm

private lemma hasDerivWithinAt_iff_hasDerivAt_of_isOpen {J : Set ℝ} {g : ℝ → ℝ} {d t : ℝ}
    (hJ_open : IsOpen J) (ht : t ∈ J) :
    HasDerivWithinAt g d J t ↔ HasDerivAt g d t :=
  ⟨fun h ↦ h.hasDerivAt (hJ_open.mem_nhds ht), fun h ↦ h.hasDerivWithinAt⟩

/-! ### Section 3: Scalar Linear ODE and Complete Integrating-Factor Solution -/

/-- Whenever $C(t) \neq 0$, the capacitive current equation $C(t)\dot{V}(t) + \dot{C}(t)V(t) = I(t)$
is algebraically equivalent to the scalar linear ordinary differential equation
$\dot{V}(t) + \frac{\dot{C}(t)}{C(t)}V(t) = \frac{I(t)}{C(t)}$. -/
theorem capCurrent_eq_iff_voltage_ode {C V I : ℝ → ℝ} {t : ℝ} (hC : C t ≠ 0) :
    capCurrent C V t = I t ↔
      deriv V t + (deriv C t / C t) * V t = capVoltageForcing C I t := by
  rw [capCurrent_apply, capVoltageForcing_apply]
  constructor
  · intro h
    rw [← h]
    field_simp
  · intro h
    have hmul : C t * (deriv V t + deriv C t / C t * V t) = C t * (I t / C t) :=
      congrArg (fun x ↦ C t * x) h
    field_simp at hmul
    linarith

private lemma hasDerivWithinAt_integratingFactorVoltage {J : Set ℝ} {C α f : ℝ → ℝ}
    {t₀ γ t : ℝ} (hJ : J.OrdConnected) (ht₀ : t₀ ∈ J) (hf : ContinuousOn f J)
    (hα : ∀ s ∈ J, HasDerivWithinAt α (deriv C s / C s) J s) (ht : t ∈ J) :
    HasDerivWithinAt (integratingFactorVoltage α f t₀ γ)
      (f t - (deriv C t / C t) * integratingFactorVoltage α f t₀ γ t) J t := by
  have hαcont : ContinuousOn α J :=
    fun s hs ↦ (hα s hs).continuousWithinAt
  have hgcont : ContinuousOn (fun τ ↦ Real.exp (α τ) * f τ) J :=
    (Real.continuous_exp.comp_continuousOn hαcont).mul hf
  have hint_deriv : HasDerivWithinAt (fun s ↦ ∫ τ in t₀..s, Real.exp (α τ) * f τ)
      (Real.exp (α t) * f t) J t :=
    hasDerivWithinAt_intervalIntegral_of_ordConnected hJ ht₀ hgcont ht
  have hexp_neg : HasDerivWithinAt (fun s ↦ Real.exp (-α s))
      (-(deriv C t / C t) * Real.exp (-α t)) J t := by
    have hneg : HasDerivWithinAt (fun s ↦ -α s) (-(deriv C t / C t)) J t :=
      (hα t ht).fun_neg
    have hcomp := (Real.hasDerivAt_exp (-α t)).comp_hasDerivWithinAt t hneg
    simpa only [Function.comp_def, mul_comm] using hcomp
  have hterm1 := hexp_neg.fun_mul hint_deriv
  have hterm2 := hexp_neg.const_mul γ
  have hsum := hterm1.fun_add hterm2
  rw [integratingFactorVoltage_def]
  refine hsum.congr_deriv ?_
  dsimp only
  have hexp_cancel : Real.exp (-α t) * Real.exp (α t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    -(deriv C t / C t) * Real.exp (-α t) * (∫ τ in t₀..t, Real.exp (α τ) * f τ) +
        Real.exp (-α t) * (Real.exp (α t) * f t) +
        γ * (-(deriv C t / C t) * Real.exp (-α t))
      = (Real.exp (-α t) * Real.exp (α t)) * f t -
          (deriv C t / C t) *
            (Real.exp (-α t) * (∫ τ in t₀..t, Real.exp (α τ) * f τ) + γ * Real.exp (-α t)) := by
          ring
    _ = f t -
          (deriv C t / C t) *
            (Real.exp (-α t) * (∫ τ in t₀..t, Real.exp (α τ) * f τ) + γ * Real.exp (-α t)) := by
          rw [hexp_cancel, one_mul]

/-- Exact initial-value characterization of the scalar linear capacitor voltage ODE on an arbitrary
order-connected time domain $J \subseteq \mathbb{R}$ containing $t_0$: under continuity of $f$ on
$J$ and $\dot{\alpha}(t) = \dot{C}(t)/C(t)$ within $J$, $V$ solves
$\dot{V}(t) = f(t) - \frac{\dot{C}(t)}{C(t)}V(t)$ within $J$ with $V(t_0) = V_0$ if and only if
$V(t)$ equals `integratingFactorVoltage α f t₀ (Real.exp (α t₀) * V₀) t` for all $t \in J$. -/
theorem voltage_ode_ivp_iff_integratingFactorVoltage {J : Set ℝ} {C α f V : ℝ → ℝ}
    {t₀ V₀ : ℝ} (hJ : J.OrdConnected) (ht₀ : t₀ ∈ J) (hf : ContinuousOn f J)
    (hα : ∀ t ∈ J, HasDerivWithinAt α (deriv C t / C t) J t) :
    (V t₀ = V₀ ∧ ∀ t ∈ J, HasDerivWithinAt V (f t - (deriv C t / C t) * V t) J t) ↔
      ∀ t ∈ J, V t = integratingFactorVoltage α f t₀ (Real.exp (α t₀) * V₀) t := by
  let γ₀ := Real.exp (α t₀) * V₀
  have hinit : integratingFactorVoltage α f t₀ γ₀ t₀ = V₀ := by
    rw [integratingFactorVoltage_self]
    dsimp only [γ₀]
    rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  constructor
  · rintro ⟨hVt₀, hode⟩ t ht
    let W : ℝ → ℝ := fun s ↦ V s - integratingFactorVoltage α f t₀ γ₀ s
    have hW_deriv : ∀ s ∈ J, HasDerivWithinAt (fun τ ↦ Real.exp (α τ) * W τ) 0 J s := by
      intro s hs
      have hsol := hasDerivWithinAt_integratingFactorVoltage (γ := γ₀) hJ ht₀ hf hα hs
      have hW_s : HasDerivWithinAt W (-(deriv C s / C s) * W s) J s := by
        refine ((hode s hs).fun_sub hsol).congr_deriv ?_
        dsimp only [W]
        ring
      have hexp_pos : HasDerivWithinAt (fun τ ↦ Real.exp (α τ))
          (Real.exp (α s) * (deriv C s / C s)) J s := by
        have hcomp := (Real.hasDerivAt_exp (α s)).comp_hasDerivWithinAt s (hα s hs)
        simpa only [Function.comp_def] using hcomp
      refine (hexp_pos.fun_mul hW_s).congr_deriv ?_
      ring
    have hconst := eq_of_hasDerivWithinAt_zero_of_ordConnected hJ hW_deriv ht ht₀
    have hWt₀ : W t₀ = 0 := by
      dsimp only [W]
      rw [hVt₀, hinit, sub_self]
    rw [hWt₀, mul_zero] at hconst
    have hWt : W t = 0 := (mul_eq_zero.mp hconst).resolve_left (Real.exp_ne_zero (α t))
    exact sub_eq_zero.mp hWt
  · intro hVeq
    refine ⟨(hVeq t₀ ht₀).trans hinit, fun t ht ↦ ?_⟩
    have hsol := hasDerivWithinAt_integratingFactorVoltage (γ := γ₀) hJ ht₀ hf hα ht
    have hsol' : HasDerivWithinAt (integratingFactorVoltage α f t₀ γ₀)
        (f t - (deriv C t / C t) * V t) J t := by
      refine hsol.congr_deriv ?_
      rw [← hVeq t ht]
    exact hsol'.congr (fun s hs ↦ hVeq s hs) (hVeq t ht)

/-- General-solution characterization of the scalar linear capacitor voltage ODE on an arbitrary
order-connected time domain $J \subseteq \mathbb{R}$ containing $t_0$: under continuity of $f$ on
$J$ and $\dot{\alpha}(t) = \dot{C}(t)/C(t)$ within $J$, $V$ solves
$\dot{V}(t) = f(t) - \frac{\dot{C}(t)}{C(t)}V(t)$ within $J$ if and only if there exists a
constant $\gamma \in \mathbb{R}$ such that `V t = integratingFactorVoltage α f t₀ γ t` for all
$t \in J$. -/
theorem voltage_ode_iff_integratingFactorVoltage {J : Set ℝ} {C α f V : ℝ → ℝ} {t₀ : ℝ}
    (hJ : J.OrdConnected) (ht₀ : t₀ ∈ J) (hf : ContinuousOn f J)
    (hα : ∀ t ∈ J, HasDerivWithinAt α (deriv C t / C t) J t) :
    (∀ t ∈ J, HasDerivWithinAt V (f t - (deriv C t / C t) * V t) J t) ↔
      ∃ γ : ℝ, ∀ t ∈ J, V t = integratingFactorVoltage α f t₀ γ t := by
  constructor
  · intro hode
    refine ⟨Real.exp (α t₀) * V t₀, ?_⟩
    exact (voltage_ode_ivp_iff_integratingFactorVoltage hJ ht₀ hf hα).mp ⟨rfl, hode⟩
  · rintro ⟨γ, hVeq⟩ t ht
    have hsol := hasDerivWithinAt_integratingFactorVoltage (γ := γ) hJ ht₀ hf hα ht
    have hsol' : HasDerivWithinAt (integratingFactorVoltage α f t₀ γ)
        (f t - (deriv C t / C t) * V t) J t := by
      refine hsol.congr_deriv ?_
      rw [← hVeq t ht]
    exact hsol'.congr (fun s hs ↦ hVeq s hs) (hVeq t ht)

/-- Two-sided derivative version of `voltage_ode_iff_integratingFactorVoltage` on an open
order-connected time domain $J \subseteq \mathbb{R}$. -/
theorem voltage_ode_open_iff_integratingFactorVoltage {J : Set ℝ} {C α f V : ℝ → ℝ} {t₀ : ℝ}
    (hJ : J.OrdConnected) (hJ_open : IsOpen J) (ht₀ : t₀ ∈ J) (hf : ContinuousOn f J)
    (hα : ∀ t ∈ J, HasDerivAt α (deriv C t / C t) t) :
    (∀ t ∈ J, HasDerivAt V (f t - (deriv C t / C t) * V t) t) ↔
      ∃ γ : ℝ, ∀ t ∈ J, V t = integratingFactorVoltage α f t₀ γ t := by
  have hα_within : ∀ t ∈ J, HasDerivWithinAt α (deriv C t / C t) J t :=
    fun t ht ↦ (hα t ht).hasDerivWithinAt
  rw [← voltage_ode_iff_integratingFactorVoltage hJ ht₀ hf hα_within]
  exact forall₂_congr fun t ht ↦ (hasDerivWithinAt_iff_hasDerivAt_of_isOpen hJ_open ht).symm

/-- Two-sided derivative initial-value version of `voltage_ode_ivp_iff_integratingFactorVoltage`
on an open order-connected time domain $J \subseteq \mathbb{R}$. -/
theorem voltage_ode_open_ivp_iff_integratingFactorVoltage {J : Set ℝ} {C α f V : ℝ → ℝ}
    {t₀ V₀ : ℝ} (hJ : J.OrdConnected) (hJ_open : IsOpen J) (ht₀ : t₀ ∈ J)
    (hf : ContinuousOn f J) (hα : ∀ t ∈ J, HasDerivAt α (deriv C t / C t) t) :
    (V t₀ = V₀ ∧ ∀ t ∈ J, HasDerivAt V (f t - (deriv C t / C t) * V t) t) ↔
      ∀ t ∈ J, V t = integratingFactorVoltage α f t₀ (Real.exp (α t₀) * V₀) t := by
  have hα_within : ∀ t ∈ J, HasDerivWithinAt α (deriv C t / C t) J t :=
    fun t ht ↦ (hα t ht).hasDerivWithinAt
  rw [← voltage_ode_ivp_iff_integratingFactorVoltage hJ ht₀ hf hα_within]
  exact and_congr_right' <|
    forall₂_congr fun t ht ↦ (hasDerivWithinAt_iff_hasDerivAt_of_isOpen hJ_open ht).symm

/-- Charge-integral representation of the complete solution to the time-varying capacitor ODE on an
order-connected domain $J \subseteq \mathbb{R}$ where $C$ never vanishes: under continuity of $I$
on $J$ and differentiability of $C$ within $J$ with derivative `deriv C t`, $V$ solves
$\dot{V}(t) = \frac{I(t) - \dot{C}(t)V(t)}{C(t)}$ within $J$ if and only if
$V(t) = \frac{1}{C(t)}\int_{t_0}^t I(\tau)\,d\tau + \frac{C(t_0)}{C(t)}V(t_0)$ for all $t \in J$. -/
theorem voltage_ode_iff_charge_integral_div_cap {J : Set ℝ} {C I V : ℝ → ℝ} {t₀ : ℝ}
    (hJ : J.OrdConnected) (ht₀ : t₀ ∈ J) (hC : ∀ t ∈ J, C t ≠ 0)
    (hCd : ∀ t ∈ J, HasDerivWithinAt C (deriv C t) J t) (hI : ContinuousOn I J) :
    (∀ t ∈ J, HasDerivWithinAt V ((I t - deriv C t * V t) / C t) J t) ↔
      ∀ t ∈ J, V t = (1 / C t) * (∫ τ in t₀..t, I τ) + (C t₀ / C t) * V t₀ := by
  let rhs : ℝ → ℝ := fun s ↦ (1 / C s) * (∫ τ in t₀..s, I τ) + (C t₀ / C s) * V t₀
  have hrhs_t₀ : rhs t₀ = V t₀ := by
    simp [rhs, div_self (hC t₀ ht₀)]
  have hrhs_deriv : ∀ t ∈ J, HasDerivWithinAt rhs ((I t - deriv C t * rhs t) / C t) J t := by
    intro t ht
    have hCt : C t ≠ 0 := hC t ht
    have hinv : HasDerivWithinAt (fun s ↦ (C s)⁻¹) (-deriv C t / C t ^ 2) J t :=
      (hCd t ht).fun_inv hCt
    have hdiv1 : HasDerivWithinAt (fun s ↦ 1 / C s) (-deriv C t / C t ^ 2) J t := by
      simpa only [one_div] using hinv
    have hdivC₀ : HasDerivWithinAt (fun s ↦ C t₀ / C s * V t₀)
        (C t₀ * (-deriv C t / C t ^ 2) * V t₀) J t := by
      simpa only [div_eq_mul_inv] using (hinv.const_mul (C t₀)).mul_const (V t₀)
    have hint : HasDerivWithinAt (fun s ↦ ∫ τ in t₀..s, I τ) (I t) J t :=
      hasDerivWithinAt_intervalIntegral_of_ordConnected hJ ht₀ hI ht
    have hsum := (hdiv1.fun_mul hint).fun_add hdivC₀
    refine hsum.congr_deriv ?_
    dsimp only [rhs]
    field_simp
    ring
  constructor
  · intro hode t ht
    let W : ℝ → ℝ := fun s ↦ C s * (V s - rhs s)
    have hW_deriv : ∀ s ∈ J, HasDerivWithinAt W 0 J s := by
      intro s hs
      have hCs : C s ≠ 0 := hC s hs
      have hdiff_s := (hode s hs).fun_sub (hrhs_deriv s hs)
      have hprod := (hCd s hs).fun_mul hdiff_s
      refine hprod.congr_deriv ?_
      field_simp
      ring
    have hconst := eq_of_hasDerivWithinAt_zero_of_ordConnected hJ hW_deriv ht ht₀
    have hWt₀ : W t₀ = 0 := by simp [W, hrhs_t₀]
    rw [hWt₀] at hconst
    have hsub : V t - rhs t = 0 := (mul_eq_zero.mp hconst).resolve_left (hC t ht)
    exact sub_eq_zero.mp hsub
  · intro hVeq t ht
    have hsol := hrhs_deriv t ht
    have hsol' : HasDerivWithinAt rhs ((I t - deriv C t * V t) / C t) J t := by
      refine hsol.congr_deriv ?_
      have heq_t : rhs t = V t := (hVeq t ht).symm
      rw [heq_t]
    exact hsol'.congr (fun s hs ↦ hVeq s hs) (hVeq t ht)

/-- Two-sided derivative version of `voltage_ode_iff_charge_integral_div_cap` on an open
order-connected time domain $J \subseteq \mathbb{R}$. -/
theorem voltage_ode_open_iff_charge_integral_div_cap {J : Set ℝ} {C I V : ℝ → ℝ} {t₀ : ℝ}
    (hJ : J.OrdConnected) (hJ_open : IsOpen J) (ht₀ : t₀ ∈ J) (hC : ∀ t ∈ J, C t ≠ 0)
    (hCd : ∀ t ∈ J, HasDerivAt C (deriv C t) t) (hI : ContinuousOn I J) :
    (∀ t ∈ J, HasDerivAt V ((I t - deriv C t * V t) / C t) t) ↔
      ∀ t ∈ J, V t = (1 / C t) * (∫ τ in t₀..t, I τ) + (C t₀ / C t) * V t₀ := by
  have hCd_within : ∀ t ∈ J, HasDerivWithinAt C (deriv C t) J t :=
    fun t ht ↦ (hCd t ht).hasDerivWithinAt
  rw [← voltage_ode_iff_charge_integral_div_cap hJ ht₀ hC hCd_within hI]
  exact forall₂_congr fun t ht ↦ (hasDerivWithinAt_iff_hasDerivAt_of_isOpen hJ_open ht).symm

/-! ### Section 3.1: Complete Solution of the Ramp-Capacitance Example -/

/-- Applying a linear voltage $V(t) = at$ to the ramp capacitance $C(t) = C_0 + \varphi t$ yields
the particular current $I(t) = (C_0 + 2\varphi t)a$. -/
theorem capCurrent_linearRampCap_linear_voltage (C₀ φ a t : ℝ) :
    capCurrent (linearRampCap C₀ φ) (fun τ ↦ a * τ) t = rampParticularCurrent C₀ φ a t := by
  have hV : HasDerivAt (fun τ ↦ a * τ) a t := hasDerivAt_const_mul a
  rw [capCurrent_linearRampCap, hV.deriv, rampParticularCurrent_apply]
  ring

/-- Differentiating the constitutive charge $Q(t) = (C_0 + \varphi t)(at)$ yields the particular
current $(C_0 + 2\varphi t)a$. -/
theorem deriv_capCharge_linearRampCap_linear_voltage (C₀ φ a t : ℝ) :
    deriv (capCharge (linearRampCap C₀ φ) (fun τ ↦ a * τ)) t = rampParticularCurrent C₀ φ a t := by
  have hV : DifferentiableAt ℝ (fun τ ↦ a * τ) t :=
    (hasDerivAt_const_mul a).differentiableAt
  rw [deriv_capCharge_eq_capCurrent (hasDerivAt_linearRampCap C₀ φ t).differentiableAt hV,
    capCurrent_linearRampCap_linear_voltage]

/-- Whenever the ramp capacitance $C(t) = C_0 + \varphi t$ is nonzero at $t$, the complete ramp
voltage $V(t) = at + \frac{C_0}{C(t)}V_0$ has derivative $a - \frac{C_0}{C(t)^2}\varphi V_0$ at
$t$. -/
theorem hasDerivAt_rampCompleteVoltage {C₀ φ a V₀ t : ℝ} (hCt : linearRampCap C₀ φ t ≠ 0) :
    HasDerivAt (rampCompleteVoltage C₀ φ a V₀)
      (a - C₀ / (linearRampCap C₀ φ t) ^ 2 * φ * V₀) t := by
  have hlin : HasDerivAt (fun τ ↦ a * τ) a t := hasDerivAt_const_mul a
  have hinv : HasDerivAt (fun τ ↦ (linearRampCap C₀ φ τ)⁻¹)
      (-φ / (linearRampCap C₀ φ t) ^ 2) t :=
    (hasDerivAt_linearRampCap C₀ φ t).fun_inv hCt
  have hhom : HasDerivAt (fun τ ↦ C₀ / linearRampCap C₀ φ τ * V₀)
      (C₀ * (-φ / (linearRampCap C₀ φ t) ^ 2) * V₀) t := by
    simpa only [div_eq_mul_inv] using (hinv.const_mul C₀).mul_const V₀
  rw [rampCompleteVoltage_def]
  refine (hlin.fun_add hhom).congr_deriv ?_
  field_simp
  ring

/-- Whenever $C_0 + \varphi t \neq 0$, the derivative of `rampCompleteVoltage C₀ φ a V₀` at `t` is
`a - C₀ / (linearRampCap C₀ φ t) ^ 2 * φ * V₀`. -/
theorem deriv_rampCompleteVoltage {C₀ φ a V₀ t : ℝ} (hCt : linearRampCap C₀ φ t ≠ 0) :
    deriv (rampCompleteVoltage C₀ φ a V₀) t = a - C₀ / (linearRampCap C₀ φ t) ^ 2 * φ * V₀ :=
  (hasDerivAt_rampCompleteVoltage hCt).deriv

/-- Complete-solution equivalence for the ramp-capacitance ODE on any order-connected domain
$J \subseteq \mathbb{R}$ containing $0$ on which $C_0 + \varphi t \neq 0$: a function $V$ satisfies
$V(0) = V_0$ and $\dot{V}(t) = \frac{(C_0 + 2\varphi t)a - \varphi V(t)}{C_0 + \varphi t}$ within
$J$ if and only if $V(t) = at + \frac{C_0}{C_0 + \varphi t}V_0$ for every $t \in J$. -/
theorem rampCompleteVoltage_solves_voltage_ode_iff {J : Set ℝ} {C₀ φ a V₀ : ℝ} {V : ℝ → ℝ}
    (hJ : J.OrdConnected) (h0 : (0 : ℝ) ∈ J) (hC : ∀ t ∈ J, linearRampCap C₀ φ t ≠ 0) :
    (V 0 = V₀ ∧ ∀ t ∈ J,
        HasDerivWithinAt V
          ((rampParticularCurrent C₀ φ a t - φ * V t) / linearRampCap C₀ φ t) J t) ↔
      ∀ t ∈ J, V t = rampCompleteVoltage C₀ φ a V₀ t := by
  have hC₀ : C₀ ≠ 0 := by
    simpa only [linearRampCap_apply, mul_zero, add_zero] using hC 0 h0
  have hCd : ∀ t ∈ J, HasDerivWithinAt (linearRampCap C₀ φ) (deriv (linearRampCap C₀ φ) t) J t := by
    intro t _
    rw [deriv_linearRampCap]
    exact (hasDerivAt_linearRampCap C₀ φ t).hasDerivWithinAt
  have hI : ContinuousOn (rampParticularCurrent C₀ φ a) J := by
    rw [rampParticularCurrent_def]
    fun_prop
  have hode_iff := voltage_ode_iff_charge_integral_div_cap (V := V) hJ h0 hC hCd hI
  have hint_eval : ∀ t : ℝ,
      ∫ τ in (0 : ℝ)..t, rampParticularCurrent C₀ φ a τ = (C₀ * t + φ * t ^ 2) * a := by
    intro t
    have hprim : ∀ τ ∈ Set.uIcc 0 t,
        HasDerivAt (fun s ↦ (C₀ * s + φ * s ^ 2) * a) (rampParticularCurrent C₀ φ a τ) τ := by
      intro τ _
      have hd1 : HasDerivAt (fun s ↦ C₀ * s) C₀ τ := hasDerivAt_const_mul C₀
      have hd2 : HasDerivAt (fun s ↦ φ * s ^ 2) (φ * (2 * τ)) τ := by
        have hsq : HasDerivAt (fun s : ℝ ↦ s * s) (1 * τ + τ * 1) τ :=
          (hasDerivAt_id' τ).fun_mul (hasDerivAt_id' τ)
        have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * τ) τ := by
          simpa only [sq, one_mul, mul_one, ← two_mul] using hsq
        exact hpow.const_mul φ
      refine ((hd1.fun_add hd2).mul_const a).congr_deriv ?_
      rw [rampParticularCurrent_apply]
      ring
    have hint_int : IntervalIntegrable (rampParticularCurrent C₀ φ a) MeasureTheory.volume 0 t := by
      have hcont : Continuous (rampParticularCurrent C₀ φ a) := by
        rw [rampParticularCurrent_def]
        fun_prop
      exact hcont.intervalIntegrable 0 t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint_int]
    ring
  have hrhs_eq : ∀ t ∈ J,
      (1 / linearRampCap C₀ φ t) * (∫ τ in (0 : ℝ)..t, rampParticularCurrent C₀ φ a τ) +
        (linearRampCap C₀ φ 0 / linearRampCap C₀ φ t) * V₀ =
      rampCompleteVoltage C₀ φ a V₀ t := by
    intro t ht
    have hCt : C₀ + φ * t ≠ 0 := hC t ht
    rw [hint_eval t, rampCompleteVoltage_apply, linearRampCap_apply, linearRampCap_apply]
    field_simp
    ring
  constructor
  · rintro ⟨hV0, hderiv⟩ t ht
    have hderiv' : ∀ s ∈ J,
        HasDerivWithinAt V
          ((rampParticularCurrent C₀ φ a s - deriv (linearRampCap C₀ φ) s * V s) /
            linearRampCap C₀ φ s) J s := by
      intro s hs
      simpa only [deriv_linearRampCap] using hderiv s hs
    have hsol := hode_iff.mp hderiv' t ht
    rw [hV0] at hsol
    exact hsol.trans (hrhs_eq t ht)
  · intro hVeq
    have hV0 : V 0 = V₀ := (hVeq 0 h0).trans (rampCompleteVoltage_zero hC₀ φ a V₀)
    refine ⟨hV0, fun t ht ↦ ?_⟩
    have hVeq' : ∀ s ∈ J,
        V s = (1 / linearRampCap C₀ φ s) * (∫ τ in (0 : ℝ)..s, rampParticularCurrent C₀ φ a τ) +
          (linearRampCap C₀ φ 0 / linearRampCap C₀ φ s) * V 0 := by
      intro s hs
      rw [hV0, hrhs_eq s hs]
      exact hVeq s hs
    have hderiv' := hode_iff.mpr hVeq' t ht
    simpa only [deriv_linearRampCap] using hderiv'

/-- Half-line specialization of `rampCompleteVoltage_solves_voltage_ode_iff` on $[0, \infty)$ under
the physical positivity assumptions $C_0 > 0$ and $\varphi > 0$. -/
theorem rampCompleteVoltage_solves_voltage_ode_on_Ici_iff {C₀ φ a V₀ : ℝ} {V : ℝ → ℝ}
    (hC₀ : 0 < C₀) (hφ : 0 < φ) :
    (V 0 = V₀ ∧ ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt V
          ((rampParticularCurrent C₀ φ a t - φ * V t) / linearRampCap C₀ φ t)
          (Set.Ici (0 : ℝ)) t) ↔
      ∀ t ∈ Set.Ici (0 : ℝ), V t = rampCompleteVoltage C₀ φ a V₀ t := by
  refine rampCompleteVoltage_solves_voltage_ode_iff Set.ordConnected_Ici
    Set.self_mem_Ici fun t ht ↦ ?_
  rw [linearRampCap_apply]
  have hnonneg : 0 ≤ φ * t := mul_nonneg hφ.le ht
  linarith

/-- Two-sided derivative version of `rampCompleteVoltage_solves_voltage_ode_iff` on an open
order-connected time domain $J \subseteq \mathbb{R}$ containing $0$ on which
$C_0 + \varphi t \neq 0$. -/
theorem rampCompleteVoltage_solves_voltage_ode_open_iff {J : Set ℝ} {C₀ φ a V₀ : ℝ} {V : ℝ → ℝ}
    (hJ : J.OrdConnected) (hJ_open : IsOpen J) (h0 : (0 : ℝ) ∈ J)
    (hC : ∀ t ∈ J, linearRampCap C₀ φ t ≠ 0) :
    (V 0 = V₀ ∧ ∀ t ∈ J,
        HasDerivAt V
          ((rampParticularCurrent C₀ φ a t - φ * V t) / linearRampCap C₀ φ t) t) ↔
      ∀ t ∈ J, V t = rampCompleteVoltage C₀ φ a V₀ t := by
  rw [← rampCompleteVoltage_solves_voltage_ode_iff hJ h0 hC]
  exact and_congr_right' <|
    forall₂_congr fun t ht ↦ (hasDerivWithinAt_iff_hasDerivAt_of_isOpen hJ_open ht).symm

/-- Maximal open-ray specialization of `rampCompleteVoltage_solves_voltage_ode_open_iff` on
$(-C_0/\varphi, \infty)$ for $C_0 > 0$ and $\varphi > 0$ (containing $t = 0$ in its interior). -/
theorem rampCompleteVoltage_solves_voltage_ode_on_Ioi_neg_div_iff {C₀ φ a V₀ : ℝ} {V : ℝ → ℝ}
    (hC₀ : 0 < C₀) (hφ : 0 < φ) :
    (V 0 = V₀ ∧ ∀ t ∈ Set.Ioi (-C₀ / φ),
        HasDerivAt V
          ((rampParticularCurrent C₀ φ a t - φ * V t) / linearRampCap C₀ φ t) t) ↔
      ∀ t ∈ Set.Ioi (-C₀ / φ), V t = rampCompleteVoltage C₀ φ a V₀ t := by
  have h0 : (0 : ℝ) ∈ Set.Ioi (-C₀ / φ) := by
    rw [Set.mem_Ioi, neg_div]
    exact neg_lt_zero.mpr (div_pos hC₀ hφ)
  refine rampCompleteVoltage_solves_voltage_ode_open_iff Set.ordConnected_Ioi isOpen_Ioi h0 ?_
  intro t ht
  rw [Set.mem_Ioi, div_lt_iff₀ hφ] at ht
  rw [linearRampCap_apply]
  linarith

/-- Evaluating the capacitive current of the complete ramp voltage solution
$V(t) = at + \frac{C_0}{C_0 + \varphi t}V_0$ at $t = 0$ yields $I(0) = C_0 a$ independently of
$V_0$ and $\varphi$, resolving the apparent $t = 0$ discrepancy between frozen-capacitance and
time-varying product-rule formulas. -/
theorem capCurrent_rampCompleteVoltage_zero {C₀ : ℝ} (φ a V₀ : ℝ) (hC₀ : C₀ ≠ 0) :
    capCurrent (linearRampCap C₀ φ) (rampCompleteVoltage C₀ φ a V₀) 0 = C₀ * a := by
  have hCt0 : linearRampCap C₀ φ 0 ≠ 0 := by
    simpa only [linearRampCap_apply, mul_zero, add_zero] using hC₀
  rw [capCurrent_linearRampCap_zero, deriv_rampCompleteVoltage hCt0,
    rampCompleteVoltage_zero hC₀ φ a V₀, linearRampCap_apply, mul_zero, add_zero]
  field_simp
  ring

/-! ### Section 3.2: Physical Causality and Charge Accumulation -/

/-- Charge accumulation law $Q(t) = Q(0) + \int_0^t I(\tau)\,d\tau$ for any charge trajectory $Q$
whose derivative equals the current $I$ on `[[0, t]]` with `I` interval-integrable on `0..t`. -/
theorem charge_eq_initial_add_integral {Q I : ℝ → ℝ} {t : ℝ}
    (hQ : ∀ τ ∈ Set.uIcc 0 t, HasDerivAt Q (I τ) τ)
    (hI : IntervalIntegrable I MeasureTheory.volume 0 t) :
    Q t = Q 0 + ∫ τ in (0 : ℝ)..t, I τ := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hQ hI]
  ring

/-- If the current $I$ is interval-integrable on every bounded interval, then the accumulated
charge $t \mapsto Q_0 + \int_0^t I(\tau)\,d\tau$ is continuous on $\mathbb{R}$ (so finite locally
integrable currents cannot produce instantaneous charge jumps). -/
theorem continuous_accumulatedCharge_of_locallyIntegrable (Q₀ : ℝ) {I : ℝ → ℝ}
    (hI : ∀ a b : ℝ, IntervalIntegrable I MeasureTheory.volume a b) :
    Continuous (fun t : ℝ ↦ Q₀ + ∫ τ in (0 : ℝ)..t, I τ) :=
  continuous_const.add (intervalIntegral.continuous_primitive hI 0)

/-- When a constant voltage $V(t) = V_0$ is applied to a differentiable time-varying capacitance
$C(t)$, the resulting capacitive current reduces to $\dot{C}(t) V_0$. -/
theorem capCurrent_const_voltage (C : ℝ → ℝ) (V₀ t : ℝ) :
    capCurrent C (fun _ ↦ V₀) t = deriv C t * V₀ := by
  rw [capCurrent_apply, deriv_const]
  ring

/-- Physical causality obstruction to instantaneous step charging: if $C$ is continuous with
$C(0) \neq 0$ and $V_0 \neq 0$, then a discontinuous step voltage ($V(0) = 0$ and $V(t) = V_0$ for
$t > 0$) cannot produce constitutive charge $Q(t) = C(t)V(t) = Q_0 + \int_0^t I(\tau)\,d\tau$ from
any locally integrable current $I : \mathbb{R} \to \mathbb{R}$. -/
theorem not_exists_locallyIntegrable_current_of_stepVoltage {C V : ℝ → ℝ} {V₀ : ℝ}
    (hC_cont : Continuous C) (hC₀ : C 0 ≠ 0) (hV₀_ne : V₀ ≠ 0)
    (hV_zero : V 0 = 0) (hV_pos : ∀ t : ℝ, 0 < t → V t = V₀) :
    ¬ ∃ (Q₀ : ℝ) (I : ℝ → ℝ),
      (∀ a b : ℝ, IntervalIntegrable I MeasureTheory.volume a b) ∧
      ∀ t : ℝ, capCharge C V t = Q₀ + ∫ τ in (0 : ℝ)..t, I τ := by
  rintro ⟨Q₀, I, hI, hQ_eq⟩
  have hcont : Continuous (capCharge C V) := by
    have heq : capCharge C V = fun t : ℝ ↦ Q₀ + ∫ τ in (0 : ℝ)..t, I τ := funext hQ_eq
    rw [heq]
    exact continuous_accumulatedCharge_of_locallyIntegrable Q₀ hI
  have hlim_zero : Filter.Tendsto (capCharge C V) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h0 : capCharge C V 0 = 0 := by simp [capCharge_apply, hV_zero]
    have hlim0 : Filter.Tendsto (capCharge C V) (nhds (0 : ℝ)) (nhds 0) := by
      simpa only [h0] using (hcont.continuousAt (x := (0 : ℝ))).tendsto
    exact hlim0.mono_left nhdsWithin_le_nhds
  have hlim_val : Filter.Tendsto (capCharge C V) (nhdsWithin 0 (Set.Ioi 0)) (nhds (C 0 * V₀)) := by
    have hcont_mul : Filter.Tendsto (fun t : ℝ ↦ C t * V₀)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (C 0 * V₀)) :=
      (hC_cont.continuousAt.mul continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
    refine hcont_mul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [capCharge_apply, hV_pos t ht]
  have heq_lim : C 0 * V₀ = 0 := tendsto_nhds_unique hlim_val hlim_zero
  exact mul_ne_zero hC₀ hV₀_ne heq_lim

/-! ### Section 3.3: Violation of Gauge Symmetry -/

/-- Shifting the capacitor voltage by a constant reference potential $\Psi$ adds the spurious
current term $\dot{C}(t)\Psi$ to $\frac{d}{dt}[C(t)(V(t) + \Psi)]$. -/
theorem deriv_capCharge_add_const {C V : ℝ → ℝ} {t : ℝ} (Ψ : ℝ) (hC : DifferentiableAt ℝ C t)
    (hV : DifferentiableAt ℝ V t) :
    deriv (capCharge C (fun τ ↦ V τ + Ψ)) t =
      C t * deriv V t + deriv C t * V t + deriv C t * Ψ := by
  have hVΨ : HasDerivAt (fun τ ↦ V τ + Ψ) (deriv V t) t := hV.hasDerivAt.add_const Ψ
  rw [(hasDerivAt_capCharge hC.hasDerivAt hVΨ).deriv]
  ring

/-- For a nonzero reference potential shift $\Psi \neq 0$, the constitutive charge derivative
$\frac{d}{dt}[C(t)V(t)]$ differs from $\frac{d}{dt}[C(t)(V(t) + \Psi)]$ at time $t$ if and only if
$\dot{C}(t) \neq 0$. -/
theorem deriv_capCharge_ne_add_const_iff {C V : ℝ → ℝ} {t Ψ : ℝ} (hC : DifferentiableAt ℝ C t)
    (hV : DifferentiableAt ℝ V t) (hΨ : Ψ ≠ 0) :
    deriv (capCharge C V) t ≠ deriv (capCharge C (fun τ ↦ V τ + Ψ)) t ↔ deriv C t ≠ 0 := by
  rw [deriv_capCharge_eq_capCurrent hC hV, capCurrent_apply, deriv_capCharge_add_const Ψ hC hV]
  constructor
  · intro hne hc0
    apply hne
    rw [hc0]
    ring
  · intro hcne heq
    have hmul : deriv C t * Ψ = 0 := by linarith
    exact mul_ne_zero hcne hΨ hmul

/-- Global gauge-invariance characterization: for differentiable $C$ and $V$ on $\mathbb{R}$, the
current $\frac{d}{dt}[C(t)V(t)]$ is invariant under every constant potential shift
$V \mapsto V + \Psi$ at all times $t$ if and only if $C$ is a constant function. -/
theorem gauge_invariant_capCharge_iff_const {C V : ℝ → ℝ} (hC : Differentiable ℝ C)
    (hV : Differentiable ℝ V) :
    (∀ Ψ t : ℝ, deriv (capCharge C V) t = deriv (capCharge C (fun τ ↦ V τ + Ψ)) t) ↔
      ∃ C₀ : ℝ, ∀ t : ℝ, C t = C₀ := by
  constructor
  · intro hinv
    have hderiv_zero : ∀ t : ℝ, deriv C t = 0 := by
      intro t
      have h1 := hinv 1 t
      rw [deriv_capCharge_eq_capCurrent (hC t) (hV t), capCurrent_apply,
        deriv_capCharge_add_const 1 (hC t) (hV t), mul_one] at h1
      linarith
    exact ⟨C 0, fun t ↦ is_const_of_deriv_eq_zero hC hderiv_zero t 0⟩
  · rintro ⟨C₀, hCconst⟩ Ψ t
    have hCeq : C = fun _ ↦ C₀ := funext hCconst
    subst hCeq
    have hc0 : deriv (fun _ : ℝ ↦ C₀) t = 0 := deriv_const t C₀
    rw [deriv_capCharge_eq_capCurrent (hC t) (hV t), capCurrent_apply,
      deriv_capCharge_add_const Ψ (hC t) (hV t), hc0]
    ring

end Papers.arxiv_2210_14057

end

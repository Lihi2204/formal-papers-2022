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

public import Papers.arxiv_2210_14057.TwoPortCompleteness

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# One-Port Port-Hamiltonian Passivity and Cyclic Energy Extraction

This module formalizes Sections 4.1 and 4.2 of Dimitri Jeltsema, *Time-Varying Capacitors as
Lossless Two-Port Devices* (`arXiv:2210.14057v1`), proving all results under standard Lean axioms
on real-valued functions and Lebesgue interval integrals.

Modeling the linear time-varying capacitor as a one-port input-state-output port-Hamiltonian
system with state $Q(t)$, input $I(t)$, output $V(t) = \partial_Q S(Q(t), t) = Q(t)/C(t)$, and
time-dependent stored energy $S(Q(t), t) = \frac{1}{2C(t)}Q^2(t)$, we establish the exact
one-port power-balance identity $\frac{d}{dt}S(Q(t), t) = V(t)I(t) - \frac{1}{2}\dot{C}(t)V^2(t)$
and deduce that one-port passivity holds if and only if $\frac{1}{2}\dot{C}(t)V^2(t) \ge 0$.
Over any closed cycle $[t_1, t_2]$ with $C(t_1) = C(t_2)$ and $V(t_1) = V(t_2)$, integration by
parts reduces the supplied electrical energy to $\int_{t_1}^{t_2} \frac{1}{2}\dot{C}(t)V^2(t)\,dt$,
so every nonconstant $C^1$ periodic positive capacitance admits a periodic charge-current profile
extracting strictly positive net energy ($\int_0^T V(t)I(t)\,dt < 0$).

## Main declarations

- **One-port port-Hamiltonian energy and passivity condition (Section 4.1)**:
  - `Papers.arxiv_2210_14057.onePortCapEnergy`,
    `Papers.arxiv_2210_14057.onePortCapEnergy_def`,
    `Papers.arxiv_2210_14057.onePortCapEnergy_apply`,
    `Papers.arxiv_2210_14057.onePortCapEnergy_eq_twoPortCapEnergy`,
    `Papers.arxiv_2210_14057.onePortCapEnergy_nonneg`,
    `Papers.arxiv_2210_14057.onePortCapEnergy_eq_zero_iff`.
  - `Papers.arxiv_2210_14057.hasDerivAt_onePortCapEnergy_charge`,
    `Papers.arxiv_2210_14057.hasDerivAt_onePortCapEnergy_eq_power_sub_dissipation`,
    `Papers.arxiv_2210_14057.deriv_onePortCapEnergy_le_power_iff`,
    `Papers.arxiv_2210_14057.deriv_onePortCapEnergy_eq_power_iff`,
    `Papers.arxiv_2210_14057.constCap_onePort_lossless`,
    `Papers.arxiv_2210_14057.linearRampCap_onePort_dissipation_nonneg`,
    `Papers.arxiv_2210_14057.nonneg_integral_suppliedEnergy_of_nonneg_derivCap`.
- **Linear cyclic capacitance and cyclic energy extraction (Section 4.2)**:
  - `Papers.arxiv_2210_14057.integral_voltage_mul_capCurrent_eq_sub_sub_integral`,
    `Papers.arxiv_2210_14057.integral_voltage_mul_capCurrent_eq_half_boundary_add_integral`,
    `Papers.arxiv_2210_14057.cyclic_supplied_energy_eq_integral_half_derivCap`,
    `Papers.arxiv_2210_14057.exists_cyclic_energy_extraction_of_nonconst_periodic`,
    `Papers.arxiv_2210_14057.onePortCapBehavior`,
    `Papers.arxiv_2210_14057.mem_onePortCapBehavior_iff`,
    `Papers.arxiv_2210_14057.isLosslessPassiveBehavior_onePortCapBehavior_const`,
    `Papers.arxiv_2210_14057.not_isCycloPassiveBehavior_onePortCapBehavior_of_nonconst_periodic`,
    `Papers.arxiv_2210_14057.not_isPassiveBehavior_onePortCapBehavior_of_nonconst_periodic`.

## Source correspondence

Corresponds to Dimitri Jeltsema, *Time-Varying Capacitors as Lossless Two-Port Devices*,
`arXiv:2210.14057v1` (`Jeltsema_TV_caps_V10.tex`, lines 123–176):
- Section 4 & Section 4.1: `\label{eq:passivity}`, and `\label{eq:dotC_cond}`
  (lines 123–162).
- Section 4.2 (`Linear cyclic capacitance`): `\label{eq:LTVcap_suppliedE}` and existence of a
  cyclic energy-extracting excitation for any nonconstant periodic capacitance (lines 163–176).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_14057

open PaperLib

/-! ### Section 4.1: One-Port Port-Hamiltonian Formulation and Passivity Condition -/

/-- Time-dependent stored electrostatic energy $S(Q, t) = \frac{1}{2C(t)}Q^2$ of the one-port
linear time-varying capacitor. -/
noncomputable def onePortCapEnergy (C : ℝ → ℝ) (Q t : ℝ) : ℝ :=
  (1 / (2 * C t)) * Q ^ 2

/-- Definitional equality for `onePortCapEnergy`. -/
theorem onePortCapEnergy_def (C : ℝ → ℝ) :
    onePortCapEnergy C = fun Q t ↦ (1 / (2 * C t)) * Q ^ 2 :=
  rfl

/-- Evaluation of `onePortCapEnergy` at charge `Q` and time `t`. -/
@[simp, grind =]
theorem onePortCapEnergy_apply (C : ℝ → ℝ) (Q t : ℝ) :
    onePortCapEnergy C Q t = (1 / (2 * C t)) * Q ^ 2 :=
  rfl

/-- Identification of the one-port time-dependent stored energy $S(Q, t)$ with the two-port state
energy $S(Q, C(t))$. -/
theorem onePortCapEnergy_eq_twoPortCapEnergy (C : ℝ → ℝ) (Q t : ℝ) :
    onePortCapEnergy C Q t = twoPortCapEnergy Q (C t) :=
  rfl

/-- One-port stored electrostatic energy is nonnegative whenever $C(t) > 0$. -/
theorem onePortCapEnergy_nonneg {C : ℝ → ℝ} {Q t : ℝ} (hC : 0 < C t) :
    0 ≤ onePortCapEnergy C Q t :=
  twoPortCapEnergy_nonneg hC

/-- For nonzero capacitance $C(t) \neq 0$, the one-port stored energy vanishes if and only if
$Q = 0$. -/
theorem onePortCapEnergy_eq_zero_iff {C : ℝ → ℝ} {Q t : ℝ} (hC : C t ≠ 0) :
    onePortCapEnergy C Q t = 0 ↔ Q = 0 :=
  twoPortCapEnergy_eq_zero_iff hC

/-- Conjugated electrical port output $V = \frac{\partial S}{\partial Q}(Q, t) = Q / C(t)$ in the
one-port port-Hamiltonian formulation when $C(t) \neq 0$. -/
theorem hasDerivAt_onePortCapEnergy_charge {C : ℝ → ℝ} (Q t : ℝ) (hC : C t ≠ 0) :
    HasDerivAt (fun q ↦ onePortCapEnergy C q t) (twoPortCapVoltage Q (C t)) Q :=
  hasDerivAt_twoPortCapEnergy_left Q hC

/-- One-port power-balance identity: along trajectories with $C(t) \neq 0$, $\dot{Q}(t) = i'$, and
$\dot{C}(t) = c'$, the time derivative of $S(Q(t), t)$ equals
$V(t)I(t) - \frac{1}{2}\dot{C}(t)V^2(t)$ where $V(t) = Q(t)/C(t)$. -/
theorem hasDerivAt_onePortCapEnergy_eq_power_sub_dissipation {C Q : ℝ → ℝ} {c' i' t : ℝ}
    (hC : C t ≠ 0) (hQ : HasDerivAt Q i' t) (hC' : HasDerivAt C c' t) :
    HasDerivAt (fun τ ↦ onePortCapEnergy C (Q τ) τ)
      (twoPortCapVoltage (Q t) (C t) * i' -
        (1 / 2) * c' * (twoPortCapVoltage (Q t) (C t)) ^ 2) t := by
  have htwo := hasDerivAt_twoPortCapEnergy hC hQ hC'
  refine htwo.congr_deriv ?_
  rw [twoPortCapVoltage_apply, twoPortCapForce_apply]
  field_simp [hC]
  ring

/-- Differential passivity equivalence: $V I - \frac{1}{2}\dot{C} V^2 \le V I$ holds if and only
if $\frac{1}{2}\dot{C} V^2 \ge 0$. -/
theorem deriv_onePortCapEnergy_le_power_iff (v i c' : ℝ) :
    v * i - (1 / 2) * c' * v ^ 2 ≤ v * i ↔ 0 ≤ (1 / 2) * c' * v ^ 2 := by
  constructor <;> intro h <;> linarith

/-- Differential losslessness equivalence: $V I - \frac{1}{2}\dot{C} V^2 = V I$ holds if and only
if $\dot{C} = 0$ or $V = 0$. -/
theorem deriv_onePortCapEnergy_eq_power_iff (v i c' : ℝ) :
    v * i - (1 / 2) * c' * v ^ 2 = v * i ↔ c' = 0 ∨ v = 0 := by
  constructor
  · intro heq
    have hzero : (1 / 2) * c' * v ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp hzero with h1 | hv2
    · rcases mul_eq_zero.mp h1 with hhalf | hc
      · norm_num at hhalf
      · exact Or.inl hc
    · exact Or.inr (sq_eq_zero_iff.mp hv2)
  · rintro (rfl | rfl) <;> ring

/-- A constant capacitor $C(t) = C_0$ ($C_0 \neq 0$) is lossless in the one-port formulation:
$\frac{d}{dt}S(Q(t), t) = V(t)I(t)$. -/
theorem constCap_onePort_lossless {C₀ : ℝ} (hC₀ : C₀ ≠ 0) {Q : ℝ → ℝ} {i' t : ℝ}
    (hQ : HasDerivAt Q i' t) :
    HasDerivAt (fun τ ↦ onePortCapEnergy (fun _ ↦ C₀) (Q τ) τ)
      (twoPortCapVoltage (Q t) C₀ * i') t := by
  have h := hasDerivAt_onePortCapEnergy_eq_power_sub_dissipation (C := fun _ ↦ C₀) hC₀ hQ
    (hasDerivAt_const t C₀)
  simpa only [zero_mul, mul_zero, sub_zero] using h

/-- For a linearly increasing ramp capacitance $C(t) = C_0 + \varphi t$ with $\varphi \ge 0$,
the one-port dissipation term $\frac{1}{2}\dot{C}(t)v^2$ is always nonnegative (and strictly
positive whenever $\varphi > 0$ and $v \neq 0$). -/
theorem linearRampCap_onePort_dissipation_nonneg (C₀ : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) (v t : ℝ) :
    0 ≤ (1 / 2) * deriv (linearRampCap C₀ φ) t * v ^ 2 := by
  rw [deriv_linearRampCap]
  positivity

/-- If $C(t) > 0$ and $\dot{C}(t) \ge 0$ along $[0, t]$ ($t \ge 0$) and the one-port capacitor is
initially at rest ($Q(0) = 0$), then the supplied electrical energy $\int_0^t V(\tau)I(\tau)\,d\tau$
is nonnegative. -/
theorem nonneg_integral_suppliedEnergy_of_nonneg_derivCap {C Q : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hC_pos : ∀ τ ∈ Set.uIcc 0 t, 0 < C τ)
    (hC_diff : ∀ τ ∈ Set.uIcc 0 t, HasDerivAt C (deriv C τ) τ)
    (hQ_diff : ∀ τ ∈ Set.uIcc 0 t, HasDerivAt Q (deriv Q τ) τ)
    (hC_nonneg : ∀ τ ∈ Set.uIcc 0 t, 0 ≤ deriv C τ)
    (hQ₀ : Q 0 = 0)
    (hint_pow : IntervalIntegrable (fun τ ↦ twoPortCapVoltage (Q τ) (C τ) * deriv Q τ)
      MeasureTheory.volume 0 t)
    (hint_diss : IntervalIntegrable
      (fun τ ↦ (1 / 2) * deriv C τ * (twoPortCapVoltage (Q τ) (C τ)) ^ 2)
      MeasureTheory.volume 0 t) :
    0 ≤ ∫ τ in (0 : ℝ)..t, twoPortCapVoltage (Q τ) (C τ) * deriv Q τ := by
  have hderiv : ∀ τ ∈ Set.uIcc 0 t,
      HasDerivAt (fun s ↦ onePortCapEnergy C (Q s) s)
        (twoPortCapVoltage (Q τ) (C τ) * deriv Q τ -
          (1 / 2) * deriv C τ * (twoPortCapVoltage (Q τ) (C τ)) ^ 2) τ :=
    fun τ hτ ↦ hasDerivAt_onePortCapEnergy_eq_power_sub_dissipation (hC_pos τ hτ).ne'
      (hQ_diff τ hτ) (hC_diff τ hτ)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_pow.sub hint_diss)
  rw [intervalIntegral.integral_sub hint_pow hint_diss] at hftc
  have hS₀ : onePortCapEnergy C (Q 0) 0 = 0 := by
    rw [hQ₀, onePortCapEnergy_apply]
    ring
  have hSt : 0 ≤ onePortCapEnergy C (Q t) t :=
    onePortCapEnergy_nonneg (hC_pos t Set.right_mem_uIcc)
  have hdiss_nonneg : 0 ≤ ∫ τ in (0 : ℝ)..t,
      (1 / 2) * deriv C τ * (twoPortCapVoltage (Q τ) (C τ)) ^ 2 := by
    refine intervalIntegral.integral_nonneg ht fun τ hτ ↦ ?_
    have hτ' : τ ∈ Set.uIcc 0 t := by rwa [Set.uIcc_of_le ht]
    have hcd := hC_nonneg τ hτ'
    positivity
  linarith

/-! ### Section 4.2: Linear Cyclic Capacitance and Cyclic Energy Extraction -/

private lemma hasDerivAt_cap_mul_voltage_sq {C V : ℝ → ℝ} {c' v' t : ℝ}
    (hC : HasDerivAt C c' t) (hV : HasDerivAt V v' t) :
    HasDerivAt (fun τ ↦ C τ * V τ ^ 2)
      (V t * (C t * v' + c' * V t) + C t * V t * v') t := by
  have hpow : HasDerivAt (fun τ ↦ V τ ^ 2) (v' * V t + V t * v') t := by
    simpa only [sq] using hV.fun_mul hV
  refine (hC.fun_mul hpow).congr_deriv ?_
  ring

private lemma hasDerivAt_half_cap_mul_voltage_sq {C V : ℝ → ℝ} {c' v' t : ℝ}
    (hC : HasDerivAt C c' t) (hV : HasDerivAt V v' t) :
    HasDerivAt (fun τ ↦ (1 / 2) * (C τ * V τ ^ 2))
      (V t * (C t * v' + c' * V t) - (1 / 2) * c' * V t ^ 2) t := by
  refine ((hasDerivAt_cap_mul_voltage_sq hC hV).const_mul (1 / 2)).congr_deriv ?_
  ring

/-- Integration-by-parts identity for the supplied electrical energy of a one-port linear
time-varying capacitor on $[t_1, t_2]$:
$\int_{t_1}^{t_2} V(t)I(t)\,dt =
C(t_2)V^2(t_2) - C(t_1)V^2(t_1) - \int_{t_1}^{t_2} C(t)V(t)\dot{V}(t)\,dt$. -/
theorem integral_voltage_mul_capCurrent_eq_sub_sub_integral {C V : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hC : ∀ t ∈ Set.uIcc t₁ t₂, HasDerivAt C (deriv C t) t)
    (hV : ∀ t ∈ Set.uIcc t₁ t₂, HasDerivAt V (deriv V t) t)
    (hint₁ : IntervalIntegrable (fun t ↦ V t * capCurrent C V t) MeasureTheory.volume t₁ t₂)
    (hint₂ : IntervalIntegrable (fun t ↦ C t * V t * deriv V t) MeasureTheory.volume t₁ t₂) :
    ∫ t in t₁..t₂, V t * capCurrent C V t =
      C t₂ * V t₂ ^ 2 - C t₁ * V t₁ ^ 2 - ∫ t in t₁..t₂, C t * V t * deriv V t := by
  have hderiv : ∀ t ∈ Set.uIcc t₁ t₂,
      HasDerivAt (fun τ ↦ C τ * V τ ^ 2) (V t * capCurrent C V t + C t * V t * deriv V t) t := by
    intro t ht
    rw [capCurrent_apply]
    exact hasDerivAt_cap_mul_voltage_sq (hC t ht) (hV t ht)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint₁.add hint₂)
  rw [intervalIntegral.integral_add hint₁ hint₂] at hftc
  linarith

/-- Energy-balance decomposition on $[t_1, t_2]$:
$\int_{t_1}^{t_2} V(t)I(t)\,dt =
\frac{1}{2}(C(t_2)V^2(t_2) - C(t_1)V^2(t_1)) + \int_{t_1}^{t_2} \frac{1}{2}\dot{C}(t)V^2(t)\,dt$. -/
theorem integral_voltage_mul_capCurrent_eq_half_boundary_add_integral {C V : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hC : ∀ t ∈ Set.uIcc t₁ t₂, HasDerivAt C (deriv C t) t)
    (hV : ∀ t ∈ Set.uIcc t₁ t₂, HasDerivAt V (deriv V t) t)
    (hint₁ : IntervalIntegrable (fun t ↦ V t * capCurrent C V t) MeasureTheory.volume t₁ t₂)
    (hint₂ : IntervalIntegrable (fun t ↦ (1 / 2) * deriv C t * V t ^ 2)
      MeasureTheory.volume t₁ t₂) :
    ∫ t in t₁..t₂, V t * capCurrent C V t =
      (1 / 2) * (C t₂ * V t₂ ^ 2 - C t₁ * V t₁ ^ 2) +
        ∫ t in t₁..t₂, (1 / 2) * deriv C t * V t ^ 2 := by
  have hderiv : ∀ t ∈ Set.uIcc t₁ t₂,
      HasDerivAt (fun τ ↦ (1 / 2) * (C τ * V τ ^ 2))
        (V t * capCurrent C V t - (1 / 2) * deriv C t * V t ^ 2) t := by
    intro t ht
    rw [capCurrent_apply]
    exact hasDerivAt_half_cap_mul_voltage_sq (hC t ht) (hV t ht)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint₁.sub hint₂)
  rw [intervalIntegral.integral_sub hint₁ hint₂] at hftc
  linarith

/-- Cyclic supplied-energy identity: over any interval $[t_1, t_2]$ with $C(t_1) = C(t_2)$ and
$V(t_1) = V(t_2)$, the supplied electrical energy equals
$\int_{t_1}^{t_2} \frac{1}{2}\dot{C}(t)V^2(t)\,dt$. -/
theorem cyclic_supplied_energy_eq_integral_half_derivCap {C V : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hC : ∀ t ∈ Set.uIcc t₁ t₂, HasDerivAt C (deriv C t) t)
    (hV : ∀ t ∈ Set.uIcc t₁ t₂, HasDerivAt V (deriv V t) t)
    (hint₁ : IntervalIntegrable (fun t ↦ V t * capCurrent C V t) MeasureTheory.volume t₁ t₂)
    (hint₂ : IntervalIntegrable (fun t ↦ (1 / 2) * deriv C t * V t ^ 2) MeasureTheory.volume t₁ t₂)
    (hC_cyc : C t₁ = C t₂) (hV_cyc : V t₁ = V t₂) :
    ∫ t in t₁..t₂, V t * capCurrent C V t =
      ∫ t in t₁..t₂, (1 / 2) * deriv C t * V t ^ 2 := by
  rw [integral_voltage_mul_capCurrent_eq_half_boundary_add_integral hC hV hint₁ hint₂,
    hC_cyc, hV_cyc]
  ring

private noncomputable def smoothBump (t₀ δ t : ℝ) : ℝ :=
  (max 0 (δ ^ 2 - (t - t₀) ^ 2)) ^ 2

private lemma hasDerivAt_smoothBump (t₀ δ t : ℝ) :
    HasDerivAt (smoothBump t₀ δ) (-4 * (t - t₀) * max 0 (δ ^ 2 - (t - t₀) ^ 2)) t := by
  let g : ℝ → ℝ := fun s ↦ δ ^ 2 - (s - t₀) ^ 2
  have hg : ∀ s : ℝ, HasDerivAt g (-2 * (s - t₀)) s := by
    intro s
    have hsub : HasDerivAt (fun u : ℝ ↦ u - t₀) 1 s := (hasDerivAt_id' s).sub_const t₀
    have hsq : HasDerivAt (fun u : ℝ ↦ (u - t₀) ^ 2) (1 * (s - t₀) + (s - t₀) * 1) s := by
      simpa only [sq] using hsub.fun_mul hsub
    refine ((hasDerivAt_const s (δ ^ 2)).sub hsq).congr_deriv ?_
    ring
  rcases lt_trichotomy (g t) 0 with hlt | heq | hgt
  · have hopen : IsOpen {s : ℝ | g s < 0} := isOpen_lt (by fun_prop) continuous_const
    have hmax0 : max 0 (g t) = 0 := max_eq_left hlt.le
    rw [hmax0, mul_zero]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hlt] with s hs
    simp [smoothBump, g, max_eq_left (le_of_lt hs)]
  · have hmax0 : max 0 (g t) = 0 := by rw [heq, max_self]
    rw [hmax0, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hnorm : Filter.Tendsto
        (fun s : ℝ ↦ s⁻¹ • (smoothBump t₀ δ (t + s) - smoothBump t₀ δ t))
        (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have h_eq : (fun s : ℝ ↦ s⁻¹ • (smoothBump t₀ δ (t + s) - smoothBump t₀ δ t)) =
          fun s : ℝ ↦ s⁻¹ * (max 0 (g (t + s))) ^ 2 := by
        ext s
        have hb0 : smoothBump t₀ δ t = 0 := by simp [smoothBump, g, heq]
        rw [hb0, sub_zero]
        simp [smoothBump, g, smul_eq_mul]
      rw [h_eq]
      have h_bound : ∀ s : ℝ,
          ‖s⁻¹ * (max 0 (g (t + s))) ^ 2‖ ≤ ‖s‖ * (2 * |t - t₀| + |s|) ^ 2 := by
        intro s
        have hgs : g (t + s) = -s * (2 * (t - t₀) + s) := by
          dsimp only [g]
          have hgt0 : δ ^ 2 - (t - t₀) ^ 2 = 0 := heq
          calc
            δ ^ 2 - (t + s - t₀) ^ 2
              = (δ ^ 2 - (t - t₀) ^ 2) - s * (2 * (t - t₀) + s) := by ring
            _ = -s * (2 * (t - t₀) + s) := by rw [hgt0]; ring
        have hmax_le : |max 0 (g (t + s))| ≤ |s| * (2 * |t - t₀| + |s|) := by
          have h0 : 0 ≤ max 0 (g (t + s)) := le_max_left _ _
          rw [abs_of_nonneg h0]
          rcases le_total (g (t + s)) 0 with hle | hge
          · rw [max_eq_left hle]
            positivity
          · rw [max_eq_right hge, hgs]
            calc
              -s * (2 * (t - t₀) + s) ≤ |-s * (2 * (t - t₀) + s)| := le_abs_self _
              _ = |s| * |2 * (t - t₀) + s| := by rw [abs_mul, abs_neg]
              _ ≤ |s| * (2 * |t - t₀| + |s|) := by
                  gcongr
                  calc
                    |2 * (t - t₀) + s| ≤ |2 * (t - t₀)| + |s| := abs_add_le _ _
                    _ = 2 * |t - t₀| + |s| := by rw [abs_mul, abs_of_pos two_pos]
        rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_pow]
        by_cases hs0 : s = 0
        · subst hs0
          simp
        · calc
            |s|⁻¹ * |max 0 (g (t + s))| ^ 2
              ≤ |s|⁻¹ * (|s| * (2 * |t - t₀| + |s|)) ^ 2 := by gcongr
            _ = |s| * (2 * |t - t₀| + |s|) ^ 2 := by
                field_simp [abs_ne_zero.mpr hs0]
            _ = ‖s‖ * (2 * |t - t₀| + |s|) ^ 2 := by rw [Real.norm_eq_abs]
      have hlim_rhs : Filter.Tendsto (fun s : ℝ ↦ ‖s‖ * (2 * |t - t₀| + |s|) ^ 2)
          (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
        have hcont : Continuous (fun s : ℝ ↦ ‖s‖ * (2 * |t - t₀| + |s|) ^ 2) := by fun_prop
        have ht0 : ContinuousAt (fun s : ℝ ↦ ‖s‖ * (2 * |t - t₀| + |s|) ^ 2) 0 := hcont.continuousAt
        have hlim0 : Filter.Tendsto (fun s : ℝ ↦ ‖s‖ * (2 * |t - t₀| + |s|) ^ 2)
            (nhds (0 : ℝ)) (nhds 0) := by
          simpa using ht0.tendsto
        exact hlim0.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      exact squeeze_zero_norm h_bound hlim_rhs
    exact hnorm
  · have hopen : IsOpen {s : ℝ | 0 < g s} := isOpen_lt continuous_const (by fun_prop)
    have hmax : max 0 (g t) = g t := max_eq_right hgt.le
    rw [hmax]
    have hpow : HasDerivAt (fun s ↦ (g s) ^ 2)
        ((-2 * (t - t₀)) * g t + g t * (-2 * (t - t₀))) t := by
      simpa only [sq] using (hg t).fun_mul (hg t)
    refine (hpow.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hopen.mem_nhds hgt] with s hs
      simp [smoothBump, g, max_eq_right (le_of_lt hs)]
    · ring

private lemma contDiff_one_smoothBump (t₀ δ : ℝ) : ContDiff ℝ 1 (smoothBump t₀ δ) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_smoothBump t₀ δ t).differentiableAt, ?_⟩
  have heq : deriv (smoothBump t₀ δ) = fun t ↦ -4 * (t - t₀) * max 0 (δ ^ 2 - (t - t₀) ^ 2) :=
    funext fun t ↦ (hasDerivAt_smoothBump t₀ δ t).deriv
  rw [heq]
  fun_prop

/-- For any $C^1$ positive periodic capacitance $C(t) > 0$ with $C(T) = C(0)$ ($T > 0$) that is not
constant on $[0, T]$, there exists a $C^1$ cyclic charge-voltage-current trajectory
$(Q, V, I)$ satisfying $Q(0) = Q(T) = 0$, $V(0) = V(T) = 0$, $V(t) = Q(t)/C(t)$,
$\dot{Q}(t) = I(t) = \frac{d}{dt}[C(t)V(t)]$, and strictly negative supplied energy over one
cycle: $\int_0^T V(t)I(t)\,dt < 0$. -/
theorem exists_cyclic_energy_extraction_of_nonconst_periodic {C : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hC_c1 : ContDiff ℝ 1 C) (hC_pos : ∀ t : ℝ, 0 < C t) (hC_per : C T = C 0)
    (hC_nonconst : ¬ ∀ t ∈ Set.Icc 0 T, C t = C 0) :
    ∃ Q V I : ℝ → ℝ,
      ContDiff ℝ 1 Q ∧
      ContDiff ℝ 1 V ∧
      Continuous I ∧
      Q 0 = 0 ∧
      Q T = 0 ∧
      V 0 = 0 ∧
      V T = 0 ∧
      (∀ t : ℝ, deriv Q t = I t) ∧
      (∀ t : ℝ, V t = Q t / C t) ∧
      (∀ t : ℝ, capCurrent C V t = I t) ∧
      ∫ t in (0 : ℝ)..T, V t * I t < 0 := by
  have hC_diff : Differentiable ℝ C := hC_c1.differentiable one_ne_zero
  have hdC_cont : Continuous (deriv C) := hC_c1.continuous_deriv le_rfl
  have hex_neg : ∃ t₀ ∈ Set.Ioo (0 : ℝ) T, deriv C t₀ < 0 := by
    by_contra! hall
    have hmono : MonotoneOn C (Set.Icc 0 T) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hC_diff.continuous.continuousOn
        hC_diff.differentiableOn ?_
      rw [interior_Icc]
      exact hall
    apply hC_nonconst
    intro t ht
    have hle1 : C 0 ≤ C t := hmono (Set.left_mem_Icc.mpr hT.le) ht ht.1
    have hle2 : C t ≤ C T := hmono ht (Set.right_mem_Icc.mpr hT.le) ht.2
    rw [hC_per] at hle2
    linarith
  obtain ⟨t₀, ht₀, hdC_neg⟩ := hex_neg
  have hopen_neg : IsOpen {t : ℝ | deriv C t < 0} := isOpen_lt hdC_cont continuous_const
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen_neg t₀ hdC_neg
  let δ : ℝ := min (min t₀ (T - t₀)) (r / 2)
  have hδ : 0 < δ := by
    have ht₀_pos : 0 < t₀ := ht₀.1
    have hTt₀_pos : 0 < T - t₀ := sub_pos.mpr ht₀.2
    have hr2 : 0 < r / 2 := half_pos hr_pos
    exact lt_min (lt_min ht₀_pos hTt₀_pos) hr2
  have hδ_le_t₀ : δ ≤ t₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le_Tt₀ : δ ≤ T - t₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_lt_r : δ < r := (min_le_right _ _).trans_lt (half_lt_self hr_pos)
  let Q : ℝ → ℝ := smoothBump t₀ δ
  let V : ℝ → ℝ := fun t ↦ Q t / C t
  let I : ℝ → ℝ := deriv Q
  have hQ_c1 : ContDiff ℝ 1 Q := contDiff_one_smoothBump t₀ δ
  have hQ_diff : Differentiable ℝ Q := hQ_c1.differentiable one_ne_zero
  have hV_c1 : ContDiff ℝ 1 V := hQ_c1.div hC_c1 (fun t ↦ (hC_pos t).ne')
  have hV_diff : Differentiable ℝ V := hV_c1.differentiable one_ne_zero
  have hI_cont : Continuous I := hQ_c1.continuous_deriv le_rfl
  have hQ0 : Q 0 = 0 := by
    have hle : δ ^ 2 - (0 - t₀) ^ 2 ≤ 0 := by nlinarith [ht₀.1, hδ, hδ_le_t₀]
    dsimp only [Q, smoothBump]
    rw [max_eq_left hle]
    ring
  have hQT : Q T = 0 := by
    have hle : δ ^ 2 - (T - t₀) ^ 2 ≤ 0 := by nlinarith [ht₀.2, hδ, hδ_le_Tt₀]
    dsimp only [Q, smoothBump]
    rw [max_eq_left hle]
    ring
  have hV0 : V 0 = 0 := by simp [V, hQ0]
  have hVT : V T = 0 := by simp [V, hQT]
  have hcap_eq : ∀ t : ℝ, capCurrent C V t = I t := by
    intro t
    have hQ_eq : Q = capCharge C V := by
      ext s
      rw [capCharge_apply]
      dsimp only [V]
      field_simp [(hC_pos s).ne']
    rw [← deriv_capCharge_eq_capCurrent (hC_diff t) (hV_diff t), ← hQ_eq]
  have hint1 : IntervalIntegrable (fun t ↦ V t * capCurrent C V t) MeasureTheory.volume 0 T := by
    have hcont : Continuous (fun t ↦ V t * capCurrent C V t) := by
      have heq : (fun t ↦ V t * capCurrent C V t) = fun t ↦ V t * I t :=
        funext fun t ↦ by rw [hcap_eq t]
      rw [heq]
      exact hV_diff.continuous.mul hI_cont
    exact hcont.intervalIntegrable 0 T
  have hint2 : IntervalIntegrable (fun t ↦ (1 / 2) * deriv C t * V t ^ 2)
      MeasureTheory.volume 0 T :=
    ((continuous_const.mul hdC_cont).mul (hV_diff.continuous.pow 2)).intervalIntegrable 0 T
  have hcyc : ∫ t in (0 : ℝ)..T, V t * I t =
      ∫ t in (0 : ℝ)..T, (1 / 2) * deriv C t * V t ^ 2 := by
    have heq : (fun t ↦ V t * I t) = fun t ↦ V t * capCurrent C V t :=
      funext fun t ↦ by rw [hcap_eq t]
    rw [heq]
    exact cyclic_supplied_energy_eq_integral_half_derivCap
      (fun t _ ↦ (hC_diff t).hasDerivAt) (fun t _ ↦ (hV_diff t).hasDerivAt)
      hint1 hint2 hC_per.symm (hV0.trans hVT.symm)
  have hpos_neg : 0 < ∫ t in (0 : ℝ)..T, -((1 / 2) * deriv C t * V t ^ 2) := by
    refine intervalIntegral.integral_pos hT ?_ ?_ ?_
    · exact ((continuous_const.mul hdC_cont).mul (hV_diff.continuous.pow 2)).neg.continuousOn
    · intro t _
      by_cases h_in : |t - t₀| < δ
      · have hdist : dist t t₀ < r := by
          rw [Real.dist_eq]
          exact h_in.trans hδ_lt_r
        have hd_neg : deriv C t < 0 := hr_sub hdist
        have hV2 : 0 ≤ V t ^ 2 := sq_nonneg (V t)
        nlinarith
      · have hle : δ ^ 2 - (t - t₀) ^ 2 ≤ 0 := by
          have hge : δ ≤ |t - t₀| := not_lt.mp h_in
          nlinarith [sq_abs (t - t₀), abs_nonneg (t - t₀), hδ]
        have hQ0' : Q t = 0 := by
          dsimp only [Q, smoothBump]
          rw [max_eq_left hle]
          ring
        have hV0' : V t = 0 := by simp [V, hQ0']
        simp [hV0']
    · refine ⟨t₀, ⟨ht₀.1.le, ht₀.2.le⟩, ?_⟩
      have hQt₀ : 0 < Q t₀ := by
        dsimp only [Q, smoothBump]
        rw [sub_self, zero_pow two_ne_zero, sub_zero, max_eq_right (sq_nonneg δ)]
        exact pow_pos (pow_pos hδ 2) 2
      have hVt₀ : 0 < V t₀ := div_pos hQt₀ (hC_pos t₀)
      have hV2 : 0 < V t₀ ^ 2 := sq_pos_of_pos hVt₀
      nlinarith
  rw [intervalIntegral.integral_neg] at hpos_neg
  refine ⟨Q, V, I, hQ_c1, hV_c1, hI_cont, hQ0, hQT, hV0, hVT, fun _ ↦ rfl, fun _ ↦ rfl, hcap_eq, ?_⟩
  linarith

/-- Behavioral one-port port-Hamiltonian model of a linear time-varying capacitor with state
$Q(t) \in \mathbb{R}$, input $u(t) = I(t) \in \mathbb{R}$, and output
$y(t) = V(t) = Q(t)/C(t) \in \mathbb{R}$ satisfying $\dot{Q}(t) = I(t)$. -/
def onePortCapBehavior (C : ℝ → ℝ) : Set ((ℝ → ℝ) × (ℝ → ℝ × ℝ)) :=
  {xw | Differentiable ℝ xw.1 ∧
    Continuous (fun t ↦ (xw.2 t).1) ∧
    (∀ t : ℝ, HasDerivAt xw.1 ((xw.2 t).1) t) ∧
    ∀ t : ℝ, (xw.2 t).2 = xw.1 t / C t}

/-- Evaluation of membership in `onePortCapBehavior`. -/
@[simp, grind =]
theorem mem_onePortCapBehavior_iff {C : ℝ → ℝ} {xw : (ℝ → ℝ) × (ℝ → ℝ × ℝ)} :
    xw ∈ onePortCapBehavior C ↔
      Differentiable ℝ xw.1 ∧
        Continuous (fun t ↦ (xw.2 t).1) ∧
        (∀ t : ℝ, HasDerivAt xw.1 ((xw.2 t).1) t) ∧
        ∀ t : ℝ, (xw.2 t).2 = xw.1 t / C t :=
  Iff.rfl

/-- A constant positive capacitor $C(t) = C_0 > 0$ defines a lossless passive one-port behavior
with stored energy $S(Q) = \frac{1}{2C_0}Q^2$. -/
theorem isLosslessPassiveBehavior_onePortCapBehavior_const {C₀ : ℝ} (hC₀ : 0 < C₀) :
    Dynamics.IsLosslessPassiveBehavior (onePortCapBehavior (fun _ ↦ C₀)) := by
  rw [Dynamics.isLosslessPassiveBehavior_iff, Dynamics.isLosslessBehavior_iff]
  refine ⟨fun q ↦ twoPortCapEnergy q C₀, fun q ↦ twoPortCapEnergy_nonneg hC₀, ?_⟩
  refine Dynamics.isLosslessStorageFunction_of_forall_hasDerivAt ?_ ?_
  · rw [Dynamics.hasLocallyIntegrableSupply_iff]
    intro xw hxw t₁ t₂
    obtain ⟨hQ, hI, -, hV⟩ := mem_onePortCapBehavior_iff.mp hxw
    have hsup : (fun t : ℝ ↦ Dynamics.passivitySupplyRate (xw.2 t)) =
        fun t ↦ (xw.1 t / C₀) * (xw.2 t).1 := by
      ext t
      rw [Dynamics.passivitySupplyRate_real, hV t]
    rw [hsup]
    exact ((hQ.continuous.div_const C₀).mul hI).intervalIntegrable t₁ t₂
  · intro xw hxw t
    obtain ⟨-, -, hQ, hV⟩ := mem_onePortCapBehavior_iff.mp hxw
    rw [Dynamics.passivitySupplyRate_real, hV t]
    have h := constCap_onePort_lossless hC₀.ne' (hQ t)
    simpa only [onePortCapEnergy_apply, twoPortCapEnergy_apply, twoPortCapVoltage_apply] using h

/-- In accordance with the Appendix passivity theory (Section 4.2), for any $C^1$ positive
periodic capacitance $C(t) > 0$ ($C(T) = C(0)$, $T > 0$) not constant on $[0, T]$, the one-port
behavior `onePortCapBehavior C` fails to be cyclo-passive (and hence fails to be passive or
lossless passive). -/
theorem not_isCycloPassiveBehavior_onePortCapBehavior_of_nonconst_periodic
    {C : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hC_c1 : ContDiff ℝ 1 C) (hC_pos : ∀ t : ℝ, 0 < C t)
    (hC_per : C T = C 0) (hC_nonconst : ¬ ∀ t ∈ Set.Icc 0 T, C t = C 0) :
    ¬ Dynamics.IsCycloPassiveBehavior (onePortCapBehavior C) := by
  intro hcyclo
  rw [Dynamics.isCycloPassiveBehavior_iff, Dynamics.isCycloDissipativeBehavior_iff] at hcyclo
  obtain ⟨Q, V, I, hQ_c1, _, hI_cont, hQ0, hQT, _, _, hQ_deriv, hV_eq, _, henergy⟩ :=
    exists_cyclic_energy_extraction_of_nonconst_periodic hT hC_c1 hC_pos hC_per hC_nonconst
  have hQ_diff : Differentiable ℝ Q := hQ_c1.differentiable one_ne_zero
  let xw : (ℝ → ℝ) × (ℝ → ℝ × ℝ) := (Q, fun t ↦ (I t, V t))
  have hxw : xw ∈ onePortCapBehavior C :=
    ⟨hQ_diff, hI_cont, fun t ↦ by
      dsimp only [xw]
      rw [← hQ_deriv t]
      exact (hQ_diff t).hasDerivAt, hV_eq⟩
  have hcyc : xw.1 T = xw.1 0 := hQT.trans hQ0.symm
  have hnonneg := (hcyclo xw hxw 0 T hT.le hcyc).2
  have hsup : (fun t : ℝ ↦ Dynamics.passivitySupplyRate (xw.2 t)) = fun t ↦ V t * I t := by
    ext t
    exact Dynamics.passivitySupplyRate_real (I t) (V t)
  rw [hsup] at hnonneg
  linarith

/-- Corollary: a nonconstant $C^1$ positive periodic capacitor is not one-port passive. -/
theorem not_isPassiveBehavior_onePortCapBehavior_of_nonconst_periodic
    {C : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hC_c1 : ContDiff ℝ 1 C) (hC_pos : ∀ t : ℝ, 0 < C t)
    (hC_per : C T = C 0) (hC_nonconst : ¬ ∀ t ∈ Set.Icc 0 T, C t = C 0) :
    ¬ Dynamics.IsPassiveBehavior (onePortCapBehavior C) :=
  fun hp ↦ not_isCycloPassiveBehavior_onePortCapBehavior_of_nonconst_periodic
    hT hC_c1 hC_pos hC_per hC_nonconst hp.isCycloPassiveBehavior

end Papers.arxiv_2210_14057
